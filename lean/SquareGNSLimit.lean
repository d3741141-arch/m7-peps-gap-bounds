import M7GNS.SquareGNS
import M7GNS.ThermodynamicActions

/-! The infinite open-volume Potts and clock physical GNS Hamiltonians. -/

namespace M7Lean.GNS

open Filter
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder Topology

/-- The centered square boxes used for the open PEPS thermodynamic limit. -/
def squareBoxForLimit (n : ℕ) : Finset SquareSite :=
  (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)) ×ˢ
    (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1))

private theorem squareBoxForLimit_exhaust (s : Finset SquareSite) :
    ∀ᶠ n in atTop, s ⊆ squareBoxForLimit n := by
  have hpoint (p : SquareSite) : ∀ᶠ n in atTop, p ∈ squareBoxForLimit n := by
    filter_upwards [eventually_ge_atTop (p.1.natAbs + p.2.natAbs)] with n hn
    rw [squareBoxForLimit, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hb : (p.1.natAbs : ℤ) + (p.2.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun _ => Finset.empty_subset _)
  | insert p s _ ih =>
    filter_upwards [hpoint p, ih] with n hp hs
    exact Finset.insert_subset_iff.mpr ⟨hp, hs⟩

private theorem squareBoxForLimit_nonempty_bonds (n : ℕ) : Nonempty (SquareOpenBond (squareBoxForLimit n)) := by
  let e : SquareOrientedEdge := ((0,0),true)
  refine ⟨⟨e, (mem_squareInternalEdges _ _).mpr ⟨?_, ?_⟩⟩⟩
  · change ((0,0) : SquareSite) ∈ squareBoxForLimit n
    simp only [squareBoxForLimit, Finset.mem_product, Finset.mem_Icc]
    omega
  · change ((1, 0) : SquareSite) ∈ squareBoxForLimit n
    simp only [squareBoxForLimit, Finset.mem_product, Finset.mem_Icc]
    omega

namespace SquareLatticeCouplings

variable {β : ℝ} (J : SquareLatticeCouplings β)
variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

omit [Nonempty S] in
private theorem squareFiniteMatrix_eq (shape : S → S → ℝ) (shift : ℝ) (hβ : 0 ≤ β)
    (t : Finset SquareSite) :
    (J.interaction shape shift hβ).finiteHamiltonian t =
      complexMatrix (squareConfigAt t S).symm
        (squarePhysicalParent ((J.atSites t hβ).tensorEnergy shape shift)) :=
  J.interaction_finiteHamiltonian shape shift hβ t

private theorem squareFiniteVector_exists (shape : S → S → ℝ) (shift : ℝ) (hβ : 0 ≤ β)
    (t : Finset SquareSite) :
    ∃ ξ : EuclideanSpace ℂ (LocalConfig (SquareSiteLabel S) t), ‖ξ‖ = 1 ∧
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := LocalConfig (SquareSiteLabel S) t))
        ((J.interaction shape shift hβ).finiteHamiltonian t) ξ = 0 := by
  rw [J.squareFiniteMatrix_eq shape shift hβ]
  let E := (J.atSites t hβ).tensorEnergy shape shift
  exact exists_normalized_complex_ground (squareConfigAt t S).symm
    (squarePhysicalParent E) (squarePEPSAmplitude E)
    (squarePEPSAmplitude_ne_zero E) (squarePhysicalParent_annihilates_PEPS E)

private theorem squareFiniteQuadratic (shape : S → S → ℝ) (shift : ℝ) (hβ : 0 ≤ β)
    (t : Finset SquareSite) (g : ℝ)
    (hg : ∀ x, x ∈ spectrum ℝ (squarePhysicalParent ((J.atSites t hβ).tensorEnergy shape shift)) →
      0 < x → g ≤ x) :
    let H := (J.interaction shape shift hβ).finiteHamiltonian t
    (H * H - g • H).PosSemidef := by
  dsimp
  rw [J.squareFiniteMatrix_eq shape shift hβ, ← map_mul, ← complexMatrix_smul, ← map_sub]
  exact complexMatrix_posSemidef _ (real_square_bound_of_spectrum
    (squarePhysicalParent_posSemidef _) g hg)

/-- The open GNS gap with the finite normalized ground vectors and the cofinal limit exposed. -/
def HasSquareGNSGapWithLimit
    (Φ : LocalInteraction SquareSite (SquareSiteLabel S) SquareOrientedEdge) (g : ℝ) : Prop :=
  ∃ (v : ∀ n, EuclideanSpace ℂ (LocalConfig (SquareSiteLabel S) (squareBoxForLimit n)))
    (U : Ultrafilter ℕ) (ω : LocalState SquareSite (SquareSiteLabel S)) (h : Φ.IsGroundState ω)
    (hs : ∀ e, IsSelfAdjoint (Φ.term e)),
    (∀ n, ‖v n‖ = 1) ∧
    (∀ n, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := LocalConfig (SquareSiteLabel S) (squareBoxForLimit n)))
      (Φ.finiteHamiltonian (squareBoxForLimit n)) (v n) = 0) ∧
    (U : Filter ℕ) ≤ atTop ∧
    (∀ (s : Finset SquareSite) (A : LocalMatrix (SquareSiteLabel S) s),
      Tendsto (volumeEval squareBoxForLimit v s A) (U : Filter ℕ) (𝓝 (ω.eval (localMatrixOf s A)))) ∧
    let T := (Φ.gnsHamiltonian ω h hs).closure
    IsSelfAdjoint T ∧ ∀ μ : ℝ, 0 < μ → μ < g →
      ∃ R : ω.Hilbert →L[ℂ] ω.Hilbert,
        (∀ y, ∃ x : T.domain, (x : ω.Hilbert) = R y ∧ T x - (μ : ℂ) • (x : ω.Hilbert) = y) ∧
        (∀ x : T.domain, R (T x - (μ : ℂ) • (x : ω.Hilbert)) = (x : ω.Hilbert))

theorem HasSquareGNSGapWithLimit.toGap
    {Φ : LocalInteraction SquareSite (SquareSiteLabel S) SquareOrientedEdge} {g : ℝ}
    (h : HasSquareGNSGapWithLimit Φ g) : HasSquareGNSGap Φ g := by
  obtain ⟨_, _, ω, hg, hs, _, _, _, _, hself, hres⟩ := h
  exact ⟨ω, hg, hs, hself, hres⟩

private theorem gnsGapOfOpenSpectra (shape : S → S → ℝ) (shift : ℝ) (hβ : 0 ≤ β)
    (g : ℝ)
    (hg : ∀ (t : Finset SquareSite) [Nonempty (SquareOpenBond t)] (x : ℝ),
      x ∈ spectrum ℝ (squarePhysicalParent ((J.atSites t hβ).tensorEnergy shape shift)) →
      0 < x → g ≤ x) :
    HasSquareGNSGapWithLimit (J.interaction shape shift hβ) g := by
  let Φ := J.interaction shape shift hβ
  let Hproj : ∀ e, IsStarProjection (Φ.term e) := J.interaction_term_projection shape shift hβ
  have hSupport (e : SquareOrientedEdge) : (Φ.support e).Nonempty :=
    ⟨e.1, by change e.1 ∈ squareBondSupport e; simp [squareBondSupport]⟩
  choose v hnorm hground using J.squareFiniteVector_exists shape shift hβ
  have hfinite (n : ℕ) :
      let H := Φ.finiteHamiltonian (squareBoxForLimit n)
      (H * H - g • H).PosSemidef := by
    let _ : Nonempty (SquareOpenBond (squareBoxForLimit n)) := squareBoxForLimit_nonempty_bonds n
    exact J.squareFiniteQuadratic shape shift hβ _ g (hg _)
  obtain ⟨U, ω, hU, hLim, h, hlocal⟩ := Φ.exists_thermodynamic_gap_state_with_limit Hproj hSupport squareBoxForLimit
    (fun n => v (squareBoxForLimit n)) (fun n => hnorm (squareBoxForLimit n)) (fun n => hground (squareBoxForLimit n))
    squareBoxForLimit_exhaust g (Eventually.of_forall hfinite)
  have hd (p : SquareSite) : (Φ.incident p).card ≤ 4 := Finset.card_le_four
  have hpair (e : SquareOrientedEdge) : (Φ.support e).card ≤ 2 := squareBondSupport_card_le e
  exact ⟨fun n => v (squareBoxForLimit n), U, ω, h, (fun e => (Hproj e).isSelfAdjoint),
    (fun n => hnorm (squareBoxForLimit n)), (fun n => hground (squareBoxForLimit n)), hU, hLim,
    Φ.projection_gnsHamiltonian_essentiallySelfAdjoint ω h Hproj 4 hd hpair,
    fun μ hμ hμg => Φ.projection_gnsHamiltonian_gap_resolvent ω h Hproj 4 hd hpair hμ hμg hlocal⟩

theorem potts_gns_gap_with_limit (hβ : 0 ≤ β) (hc : β ≤ 1/12) :
    HasSquareGNSGapWithLimit (J.pottsInteraction hβ) (3 / 4) :=
  J.gnsGapOfOpenSpectra Couplings.pottsShape (1/2) hβ (3/4)
    (fun t _ _ hx hx0 => (J.atSites t hβ).potts_tensorParent_gap hβ hc hx hx0)

theorem clock_gns_gap_with_limit (hβ : 0 ≤ β) (hc : β ≤ 1/12) :
    HasSquareGNSGapWithLimit (J.clockInteraction hβ) (3 / 4) :=
  J.gnsGapOfOpenSpectra Couplings.clockShape 0 hβ (3/4)
    (fun t _ _ hx hx0 => (J.atSites t hβ).clock_tensorParent_gap hβ hc hx hx0)

end SquareLatticeCouplings
end M7Lean.GNS
