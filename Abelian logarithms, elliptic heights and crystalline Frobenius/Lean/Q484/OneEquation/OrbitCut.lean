import Q484.General.TensorOrbit
import Q484.General.NodeSection
import Q484.General.Pair
import Q484.Criterion.RationalSection
import Q484.NodeVary.Stopping

namespace Q484.OneEquation
open Q484.General Q484.Stopping Q484.Criterion Q484.Readout Q484.NodeVary
open Filter Module MvPolynomial
open scoped Classical

variable {ι θ κ : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
  [Fintype ι] [DecidableEq ι]

/-- Clearing the rational family and adding the auxiliary scalar preserves
the stopped space, also when the specialized matrix is singular. -/
theorem cleared_stable {T : Matrix κ κ (MvPolynomial θ ℚ)}
    {L : Matrix κ κ (MvPolynomial θ ℤ)} {d : ℕ}
    (hL : ∀ i j, MvPolynomial.map (Int.castRingHom ℚ) (L i j) = d • T i j)
    {k : ℕ} (W : Submodule ℂ ((Fin k → κ) → ℂ))
    (stable : ∀ v ∈ W, ∀ x : θ → ℂ,
      (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) x))).mulVec v ∈ W) :
    ∀ v ∈ W, ∀ x : Option θ → ℂ,
      ((tensorMatrix k (scaledFamily L)).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec v ∈ W := by
  intro v hv x
  rw [tensorMatrix_map, scaledFamily_eval, cleared_eval hL, tensorMatrix_smul,
    tensorMatrix_smul, Matrix.smul_mulVec, Matrix.smul_mulVec]
  exact W.smul_mem _ (W.smul_mem _ (stable v hv _))

set_option maxHeartbeats 1300000
/-- One fixed rational cut for all polynomially bounded nodes. -/
theorem orbit_cut (k : ℕ) (T : Matrix κ κ (MvPolynomial θ ℚ)) (hT : T.det ≠ 0)
    (w : κ → ℂ) (Y : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Y z = (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (c : (Fin (k+1) → κ) → ℚ)
    (b : ℂ) (ha : aeval a f ≠ 0) (hb : b ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (fun x => ∏ j, Y z (x j)) = b * aeval z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![Y v₁, Y v₂])
    {p : ℕ} (n m deg : ℕ → ℕ) (F : ℕ → Set ((Fin (k+1) → κ) → ℤ))
    (hn : Tendsto n atTop atTop)
    (stop : ∀ᶠ r in atTop, StoppedAt T w (k+1) p (n r) (deg r) (m r) (F r))
    (B : ℕ) :
    ∀ᶠ r in atTop,
      2 ≤ finrank ℂ (equationSpace ℂ (F r)) ∧
      finrank ℚ (equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c) :
        Submodule ℚ ((Fin (k+1) → κ) → ℚ)) < finrank ℚ (equationSpace ℚ (F r)) ∧
      ∀ (z : ι → ℂ) (t : ℂ), ‖z‖ ≤ (m r:ℝ)^B → ‖t‖ ≤ (m r:ℝ)^B →
        ∃ y ∈ equationSpace ℂ (F r) ⊓ LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap,
          ‖t • ((fun x => ∏ j, Y z (x j)) - (aeval z f / aeval a f) •
            (fun x => ∏ j, Y a (x j))) - y‖ ≤ ((2:ℝ)^((m r)^4))⁻¹ := by
  obtain ⟨d,L,_,hL,_,act⟩ := tensor_orbit (k+1) T hT w Y C D orbit
  let M := tensorMatrix (k+1) (scaledFamily L)
  let h := fun x : Fin (k+1) → κ => ∏ j, w (x j)
  let Z := fun (z : ι → ℂ) (x : Fin (k+1) → κ) => ∏ j, Y z (x j)
  let W := fun r => equationSpace ℂ (F r)
  have stable := stop.mono fun r hs =>
    cleared_stable hL (W r) hs.2.2.2.2.2.1
  have close := stop.mono fun _ hs => hs.2.2.2.1
  have near := node_section M h Z _ _ act f a (continuousRationalFunctional ℂ c)
    b ha hb read B n m W hn (stop.mono fun _ hs => ⟨hs.1,hs.2.1⟩) stable close
  obtain ⟨s,hs,_⟩ := act v₁
  obtain ⟨t,ht,_⟩ := act v₂
  have pair : LinearIndependent ℂ ![orbitMap M s h, orbitMap M t h] := by
    have hp := tensor_pair k _ _ hi
    rw [hs,ht] at hp
    exact hp
  filter_upwards [near,stable,close,hn.eventually
    (eventually_two_images (h := h) (orbitMap M s) (orbitMap M t) pair)] with r cut inv dist dim
  exact ⟨dim (W r) (fun x hx => inv x hx s) (fun x hx => inv x hx t) dist,
    rational_section_rank (F r) c cut.1, cut.2⟩

#print axioms orbit_cut
end Q484.OneEquation
