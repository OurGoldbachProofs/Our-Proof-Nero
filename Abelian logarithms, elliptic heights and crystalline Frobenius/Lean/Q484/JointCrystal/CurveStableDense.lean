import Q484.General.DensePrime
import Q484.JointCrystal.CurveStablePool
namespace Q484.JointCrystal
open Q484.Scales Q484.Stopping Q484.Main Q484.Readout Filter Finset
open scoped Classical
variable {κ : Type} [Fintype κ] [DecidableEq κ]
set_option maxHeartbeats 1200000 in
theorem curve_stable_dense (F : ℕ → Set (κ → ℤ)) (T : ℕ → ℕ)
    {b d : ℕ} (hd : d = Fintype.card κ)
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    (hrows : ∀ᶠ r in atTop, ∀ f ∈ F r, ∀ i, (f i).natAbs ≤ 2^prevBits b r (j r))
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a) (A : ℝ)
    (P : ℕ → Finset ℕ) [inst : ∀ r, ∀ p : ↥(P r), Fact p.val.Prime]
    {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hs : ∀ᶠ r in atTop,
      let y := window b r (j r)
      (∀ p ∈ P r, p ≤ 2*y) ∧ c*y/Real.log y ≤ (P r).card ∧
        16*Q484.Scales.count b r (j r) ≤ (P r).card)
    (many : ∀ᶠ r in atTop, 2 * ((d + prevBits b r (j r))*d + T r) ≤ (P r).card)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) (κ → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val))),
      (∀ᶠ r in atTop, ∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-a)) →
      ∀ᶠ r in atTop, ∃ U ⊆ P r, T r < U.card ∧ ∀ p : ↥(P r), p.val ∈ U →
        ∀ g : G r, ∀ y ∈ equationSpace (ZMod p.val) (F r),
          ρ r p g y ∈ equationSpace (ZMod p.val) (F r) := by
  intro W B _ h ρ upper
  let C := fun r => ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p
  let E := fun r => complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r))
  let s := fun r => (univ : Finset (G r))
  let u := fun r => (univ : Finset (C r))
  let D := fun r => (degree b r (j r) : ℝ)
  have hD : Tendsto D atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj)
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hu := moving_ceil_upper s u E D hD (A := A) (show (0:ℝ) < 1 by norm_num) ha'
    (Eventually.of_forall (fun _ => univ_nonempty)) (by
      filter_upwards [upper] with r hr
      exact ⟨univ_nonempty, fun z _ => hr z⟩)
  filter_upwards [moving_parameters hb hc hc1 ha hj, eventually_ge_atTop 1,
    hs, many, hrows, hu] with r hpar hr hp hm hrow hup
  obtain ⟨l,x,hl,h0,h1,hx,hbudget⟩ := hpar (P r).card hp.2.1 hp.2.2
  have ht : 0 < Q484.Scales.count b r (j r) := pow_pos hr _
  have hpt := hp.2.2
  refine equation_stable_pool (c := 1) (a := a) (D := D r) (F r) (prevBits b r (j r)) d
    (by rw [← hd]; exact (Nat.lt_two_pow_self (n := d)).le) ?_ (P r) (B r) (h r) (ρ r)
    (T r) (by rwa [← hd]) (card_pos.mp (by omega)) hl ?_ h0 h1 hx
    (by simpa only [one_mul] using hbudget) ?_
  · intro f hf i
    rw [← Int.natCast_natAbs]
    exact_mod_cast hrow f hf i
  · intro p hmem
    have hprime : p.Prime := (inst r ⟨p,hmem⟩).out
    apply one_div_le_one_div_of_le (by exact_mod_cast hprime.pos)
    exact_mod_cast hp.1 p hmem
  · intro W' Z z
    simpa only [s,u,E,C,card_univ] using hup.2 z (mem_univ _)

end Q484.JointCrystal
