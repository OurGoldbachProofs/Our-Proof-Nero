import Q484.Stopping.LatticePair
import Q484.Stopping.LatticeLift
import Q484.Stopping.LatticeLabel
import Q484.Stopping.LabelSampling
import Q484.Stopping.LatticeAvoidance

namespace Q484.Stopping
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {N : ℕ} [NeZero N]

noncomputable def latticeNode (h : κ → ℂ) (f : Multiplicative (κ → ZMod N)) : ℂ :=
  integralForm ℂ (latticeLift f) h

theorem latticeNode_sub (h : κ → ℂ) (f a : Multiplicative (κ → ZMod N)) :
    latticeNode h f - latticeNode h a = integralForm ℂ (latticeLift f - latticeLift a) h := by
  simp [latticeNode, integralForm_apply, sub_mul, Finset.sum_sub_distrib]

theorem lattice_sampling (S : AddSubgroup (κ → ZMod N)) [Fintype S]
    (e : κ) (h : κ → ℂ) (he : h e ≠ 0) (s : Finset ℤ)
    (C : ℤ → Submodule ℤ (κ → ℤ)) (hC : ∀ l ∈ s, ∀ v, l • v ∈ C l)
    (L q : ℕ) (hL : (L : ℤ) = ∏ l ∈ s, l) (hs : 0 < ∏ l ∈ s, l) (hq : 0 < q)
    (hS : ∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) →
      (fun i => (v i : ZMod N)) ∈ S)
    (δ : ℝ)
    (ha : ∀ d : κ → ℤ, d ≠ 0 → (∀ i, |d i| < (N : ℤ)) →
      (∀ v : κ → ℤ, (q : ℤ) ∣ v e → (∀ l ∈ s, v ∈ C l) → (N : ℤ) ∣ ∑ i, d i * v i) →
      ‖(N : ℂ) * h e / L‖ * δ ≤ ‖integralForm ℂ d h‖)
    (m : ℕ) (hm : Fintype.card (Multiplicative (κ → ZMod N)) = m * Fintype.card (Multiplicative S))
    (M A B R H : ℝ) (hm' : (m : ℝ) ≤ Real.exp M) (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hr : 1 + R ≤ Real.exp H) (ht : (frequencyLabels κ L).card * B ≤ m * M)
    (hn : ∀ f : Multiplicative (κ → ZMod N), ‖latticeNode h f‖ ≤ R)
    (hu : 2 * Real.exp (-A) ≤ ‖(N : ℂ) * h e / L / q‖)
    (hb : Real.exp (-B) ≤ ‖(N : ℂ) * h e / L‖ * δ) :
    ∃ T : Matrix (Multiplicative (κ → ZMod N)) (Multiplicative S × Fin m) ℂ,
      T * sampleJets (latticePair S) (latticeNode h) m = 1 ∧
      sampleJets (latticePair S) (latticeNode h) m * T = 1 ∧
      (∀ p f, ‖sampleJets (latticePair S) (latticeNode h) m p f‖ ≤ Real.exp (m * H)) ∧
      ∀ f p, ‖T f p‖ ≤ Real.exp (m * (2 * M + A + H)) := by
  classical
  have ht' (f a : Multiplicative (κ → ZMod N)) (hfa : latticePair S f = latticePair S a)
      (v : κ → ℤ) (hv : (q : ℤ) ∣ v e) (hv' : ∀ l ∈ s, v ∈ C l) :
      (N : ℤ) ∣ ∑ i, (latticeLift f - latticeLift a) i * v i :=
    (latticePair_eq_iff S f a (latticeLift f - latticeLift a)
      (by intro i; simp only [Pi.sub_apply, Int.cast_sub, latticeLift_cast])).mp hfa v (hS v hv hv')
  refine label_sampling (latticePair S) (latticeNode h) m hm (latticePair_mul S)
    (latticePair_sep S) (frequencyLabels κ L) ((N : ℂ) * h e / L) q
    (fun l => integralForm ℂ l h / h e) M A B R H hm' hM hA hB hR hH hr ht hn hu ?_ ?_
  · intro f a hfa
    rw [latticeNode_sub]
    have hnz : (0 : ℤ) < N := by exact_mod_cast (NeZero.pos N)
    have hqz : (0 : ℤ) < q := by exact_mod_cast hq
    simpa only [Int.cast_natCast] using lattice_label s C hC _ e hnz hqz hs
      (latticeLift_diff_lt f a) (ht' f a hfa) h he L hL
  · intro f a hfa hne
    rw [latticeNode_sub]
    exact hb.trans (ha _ (sub_ne_zero.mpr (fun hh => hne (latticeLift_injective hh).symm))
      (latticeLift_diff_lt f a) (ht' f a hfa))

end Q484.Stopping
