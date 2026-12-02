// Integer contraction for two five-ring Gram matrices. Work is split by output row.
#include <algorithm>
#include <array>
#include <cfenv>
#include <cstdint>
#include <limits>
#include <thread>
#include <vector>

namespace {
using Spin = std::array<int, 5>;
constexpr int groups = 7 * 7 * 7 * 7 * 7;

int weight_key(const Spin& spins) {
    int key = 0;
    for (int bits : spins) {
        key = 7 * key + __builtin_popcount(static_cast<unsigned>(bits));
    }
    return key;
}

Spin load_spin(const int64_t* start) {
    return {int(start[0]), int(start[1]), int(start[2]), int(start[3]), int(start[4])};
}

template <typename Function>
void each_row(int rows, int threads, Function compute) {
    std::vector<std::thread> workers;
    for (int thread = 0; thread < threads; ++thread) {
        workers.emplace_back([&, thread]() {
            for (int first = 8 * thread; first < rows; first += 8 * threads) {
                for (int i = first; i < std::min(first + 8, rows); ++i) {
                    compute(i);
                }
            }
        });
    }
    for (auto& worker : workers) {
        worker.join();
    }
}
}

extern "C" int m7_rounding_mode_supported() {
    return std::fegetround() == FE_TONEAREST && std::numeric_limits<double>::is_iec559
        && std::numeric_limits<double>::digits == 53;
}

extern "C" void m7_gram(const int64_t* gram, const int64_t* left, const int64_t* right,
                        const int64_t* sign, int n, int terms, int threads, int64_t* output) {
    struct Entry { Spin spins; int column; int sign; };
    std::vector<std::vector<Entry>> right_by_weight(groups);
    for (int j = 0; j < n; ++j) {
        for (int k = 0; k < terms; ++k) {
            Spin state = load_spin(right + (j * terms + k) * 5);
            right_by_weight[weight_key(state)].push_back({state, j, int(sign[k])});
        }
    }
    each_row(n, threads, [&](int i) {
        int64_t* row = output + int64_t(i) * n;
        std::fill(row, row + n, 0);
        for (int k = 0; k < terms; ++k) {
            const auto a = load_spin(left + (i * terms + k) * 5);
            for (const auto& b : right_by_weight[weight_key(a)]) {
                int64_t value = sign[k] * b.sign;
                for (int ring = 0; ring < 5; ++ring) {
                    value *= gram[64 * a[ring] + b.spins[ring]];
                }
                row[b.column] += value;
            }
        }
    });
}

extern "C" void m7_left_congruence(const int64_t* raw, const int32_t* indices,
                                    const int64_t* signs, int n, int d, int terms,
                                    int threads, int64_t* output) {
    each_row(d, threads, [&](int i) {
        int64_t* row = output + int64_t(i) * n;
        std::fill(row, row + n, 0);
        for (int k = 0; k < terms; ++k) {
            int position = i * terms + k;
            const int64_t* source = raw + int64_t(indices[position]) * n;
            if (signs[position] == 1) {
                for (int j = 0; j < n; ++j) row[j] += source[j];
            } else {
                for (int j = 0; j < n; ++j) row[j] -= source[j];
            }
        }
    });
}

extern "C" void m7_right_congruence(const int64_t* middle, const int32_t* indices,
                                     const int64_t* signs, int n, int d, int terms,
                                     int threads, int64_t* output) {
    each_row(d, threads, [&](int i) {
        const int64_t* row = middle + int64_t(i) * n;
        for (int j = 0; j <= i; ++j) {
            int64_t value = 0;
            for (int k = 0; k < terms; ++k) {
                int position = j * terms + k;
                value += signs[position] * row[indices[position]];
            }
            output[int64_t(i) * d + j] = value;
        }
    });
    each_row(d, threads, [&](int i) {
        for (int j = i + 1; j < d; ++j) {
            output[int64_t(i) * d + j] = output[int64_t(j) * d + i];
        }
    });
}
