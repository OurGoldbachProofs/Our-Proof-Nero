import Q484.Main.IntegerShear
import Q484.Main.MovementSize
import Q484.Scales.Movement
import Q484.Stopping.PrimeTests

namespace Q484.Main
open Q484.Scales Q484.Stopping Q484.Readout Filter Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- An individual integral shear is fixed before the input size varies.
The finite Galois group, the prime set and all complements may vary with it. -/
theorem eventual_shear_tests (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    {b d : ℕ} (hd : d = Fintype.card (Fin k → Letter ι))
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    {c a : ℝ} (hb : 0 < b) (hc : 0 < c) (hc1 : c ≤ 1) (ha : 1 / (b : ℝ) ≤ a)
    (w : ι → ℤ) :
    ∀ᶠ r in atTop,
    let F := stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let y := window b r (j r)
    let t := Q484.Scales.count b r (j r)
    ∀ (G : Type) [Group G] [Fintype G] (P : Finset ℕ) [∀ p : ↥P, Fact p.val.Prime],
      (∀ p ∈ P, p ≤ 2*y) → c * y / Real.log y ≤ P.card → 16*t ≤ P.card →
    ∀ (B : ∀ p : ↥P, Submodule (ZMod p.val) ((Fin k → Letter ι) → ZMod p.val))
      [∀ p : ↥P, Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
      (h : ∀ p : ↥P, IsCompl (reducedEquationLattice p.val F) (B p))
      (ρ : ∀ p : ↥P, G →* (((Fin k → Letter ι) → ZMod p.val) ≃ₗ[ZMod p.val]
        ((Fin k → Letter ι) → ZMod p.val))),
      (∀ p : ↥P, ∃ g : G, ∀ z : (Fin k → Letter ι) → ZMod p.val,
        ρ p g z = ((intTensorShear k w).map (Int.castRingHom (ZMod p.val))).mulVec z) →
      (∃ z ∈ equationSpace ℂ F,
        tensorShear k (fun i => (w i : ℂ)) z ∉ equationSpace ℂ F) →
      ∃ u : Finset ↥P, u.Nonempty ∧
        (∀ i ∈ u, (univ : Finset G).card ≤ 2 * (univ.filter (fun g =>
          movesAt (fun p : ↥P => reducedEquationLattice p.val F) ρ g i)).card) ∧
        (∀ g ∈ (univ : Finset G), u.card ≤ 4 * (u.filter
          (movesAt (fun p : ↥P => reducedEquationLattice p.val F) ρ g)).card →
          successThreshold 1 a (degree b r (j r)) (Fintype.card (∀ p : ↥P,
            B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)) ≤
            (univ.filter (complementEvent (fun p : ↥P => reducedEquationLattice p.val F)
              B h ρ t g)).card) := by
  obtain ⟨M,hM⟩ := intTensorShear_bound k w
  filter_upwards [moving_parameters hb hc hc1 ha hj, eventually_ge_atTop (d*d*M),
    eventually_ge_atTop (d.factorial*d+d+1)] with r hpar hdm hr
  intro F y t G _ _ P inst hp hpc hpt B _ h ρ hρ hm
  obtain ⟨l,x,hl,h0,h1,hx,hbudget⟩ := hpar P.card hpc hpt
  have hr1 : 1 ≤ r := by omega
  have ht : 0 < t := pow_pos hr1 _
  refine prime_tests F (intTensorShear k w)
    (tensorShear k (fun i => (w i : ℂ))).toLinearMap (intTensorShear_action k w)
    hm (2^prevBits b r (j r)) M (3*t) (movement_rows k τ U v d (j r) hb hr1)
    hM ?_ P (by omega) (card_pos.mp (by omega)) B h ρ hρ hl ?_ h0 h1 hx ?_
  · intro u z huz
    rw [← hd] at huz ⊢
    exact movement_size hb hr hdm huz
  · intro p hmem
    have hprime : p.Prime := (inst ⟨p,hmem⟩).out
    apply one_div_le_one_div_of_le (by exact_mod_cast hprime.pos)
    exact_mod_cast hp p hmem
  · simpa only [one_mul] using hbudget

end Q484.Main

