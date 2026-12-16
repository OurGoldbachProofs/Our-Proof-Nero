import Q484.Compression.GlobalTangent

namespace Q484.TraceNext
open Q484.Compression Q484.Readout
open scoped Classical
variable {n N d m : ℕ} [NeZero N]

/-- Lines 576–587. Separate every pair, including the unused part of
the final rectangle, before introducing any label, box or occurrence. -/
theorem commonDirection {G : Type} (q : Fin n → ℕ) (a : Fin n)
    (u : Fin n → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) (L : ℝ)
    (hlimit : ∀ x ∈ gridFrequencySet N d q a,
      ‖tangentPairing u x‖ + ((gridFrequencySet N d q a).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(x i : ℂ)‖ ≤ L)
    (A : Matrix G (Fin n) ℤ) (target : G → ℂ) (δ : ℝ)
    (htarget : ∀ g, ‖target g - ∑ i, (A g i : ℂ)*u i‖ +
      ((gridFrequencySet N d q a).card : ℝ)^2 * (3*ε) *
        (2 * (M : ℝ) + 1)^Fintype.card (Fin n) * ∑ i, ‖(A g i : ℂ)‖ ≤ δ) :
    let s := gridFrequencySet N d q a
    ∃ v : Fin n → ℂ,
      (∀ x, ‖tangentPairing v x - tangentPairing u x‖ ≤
        (s.card : ℝ)^2 * (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n) *
          ∑ i, ‖(x i : ℂ)‖) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ ‖tangentPairing v x - tangentPairing v y‖) ∧
      (∀ x ∈ s, ‖tangentPairing v x‖ ≤ L) ∧
      ∀ g, ‖target g - ∑ i, (A g i : ℂ)*v i‖ ≤ δ := by
  intro s
  have hs : ∀ x ∈ s, ∀ i, |x i| ≤ (M : ℤ) := by
    intro x hx i
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    have hh := (distinctFrequency_bound N q a j i).le.trans (hw i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast hh
  obtain ⟨z,hsep,he⟩ := perturb_direction s (tangentPairing u) M
    (show 0 < 3 * ε by positivity) hs
  let v := fun i => z (Pi.single i 1)
  have hv : tangentPairing v = z := tangent_expansion z
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    exact he
  · rw [hv]
    exact fun x hx y hy hxy => (show ε ≤ 3 * ε / 3 by linarith).trans (hsep x hx y hy hxy)
  · rw [hv]
    intro x hx
    refine (norm_le_norm_sub_add (z x) (tangentPairing u x)).trans ?_
    rw [add_comm]
    exact (add_le_add le_rfl (he x)).trans (hlimit x hx)
  · intro g
    change ‖target g - tangentPairing v (A g)‖ ≤ δ
    rw [hv]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (tangentPairing u (A g)) _).trans ?_
    rw [norm_sub_rev (tangentPairing u (A g)) (z (A g))]
    exact (add_le_add le_rfl (he (A g))).trans (htarget g)

/-- A single vector supplies all occurrences in the global jet system. -/
theorem commonDirection_nodes {σ : Type} [Fintype σ] [DecidableEq σ]
    (full : Finset σ) (H : AddSubgroup (Fin n → ZMod N)) [Fintype H]
    (q : Fin n → ℕ) (hq : ∀ i, 0 < q i) [∀ i, NeZero (N * q i)]
    (hsize : Nat.card (Fin n → ZMod N) = N ^ Fintype.card (Fin n))
    (hm : m * Nat.card H = d * N ^ Fintype.card (Fin n))
    (a : Fin n) (v : Fin n → ℂ) (ε L : ℝ)
    (hsep : ∀ x ∈ gridFrequencySet N d q a, ∀ y ∈ gridFrequencySet N d q a,
      x ≠ y → ε ≤ ‖tangentPairing v x - tangentPairing v y‖)
    (hb : ∀ x ∈ gridFrequencySet N d q a, ‖tangentPairing v x‖ ≤ L) :
    let node := fun (φ : AddChar H ℂ) (k : Fin m) =>
      frequency (fun i => N * q i) (fun r i => (N : ℤ) * distinctTileBase q a r i)
        (tileGrouping H q hq (finDualGrid (Fin n) N) hsize hm (φ,k)).val
    (∀ j φ k, ‖gridLabelB full (fun _ => v) j (node φ k)‖ ≤ L) ∧
      ∀ j φ i k, i ≠ k → ε ≤ ‖gridLabelB full (fun _ => v) j (node φ k) -
        gridLabelB full (fun _ => v) j (node φ i)‖ := by
  intro node
  let e := tileGrouping H q hq (finDualGrid (Fin n) N) hsize hm
  let f := fun y => distinctFrequency N q a (e y).val
  have hf (y) : f y ∈ gridFrequencySet N d q a :=
    Finset.mem_image.mpr ⟨(e y).val, Finset.mem_univ _, rfl⟩
  have inj : Function.Injective f :=
    (distinctFrequency_injective N q a).comp (Subtype.val_injective.comp e.injective)
  exact ⟨fun _ φ k => hb _ (hf (φ,k)), fun _ φ i k hik =>
    hsep _ (hf (φ,k)) _ (hf (φ,i)) (fun h => hik (congrArg Prod.snd (inj h)).symm)⟩

end Q484.TraceNext
