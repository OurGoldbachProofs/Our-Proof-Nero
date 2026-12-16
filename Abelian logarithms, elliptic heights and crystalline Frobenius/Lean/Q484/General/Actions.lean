import Q484.General.Action
import Q484.General.Reflect

namespace Q484.General
open MvPolynomial Filter
variable {θ κ : Type} [Fintype θ] [Fintype κ] [DecidableEq κ]

theorem tensor_actions (k : ℕ) (L : Matrix κ κ (MvPolynomial θ ℤ))
    (P : ℕ → Finset ℕ) (large : ∀ n : ℕ, ∀ᶠ r in atTop, ∀ p ∈ P r, n < p)
    {G : ℕ → Type}
    (ρ : ∀ r, ∀ p : ↥(P r), G r → ((Fin (k+1) → κ) → ZMod p.val) →
      ((Fin (k+1) → κ) → ZMod p.val))
    (active : ℕ → Prop)
    (realize : ∀ u : θ → ℤ, ∀ᶠ r in atTop, active r → ∀ p : ↥(P r),
      (((L.map (eval u)).det : ℤ) : ZMod p.val) ≠ 0 →
      ∃ (g : G r) (M : Matrix κ κ (ZMod p.val)) (c : ZMod p.val),
        (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
        ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v)
    (x : Option θ → ℤ)
    (hx : ((tensorMatrix (k+1) (scaledFamily L)).map (eval x)).det ≠ 0) :
    ∀ᶠ r in atTop, active r → ∀ p : ↥(P r), ∃ (g : G r) (c : ZMod p.val),
      ∀ v, (((tensorMatrix (k+1) (scaledFamily L)).map (eval x)).map
        (Int.castRingHom (ZMod p.val))).mulVec v = c • ρ r p g v := by
  let u := fun i => x (some i)
  let a := (L.map (eval u)).det
  have ha : a ≠ 0 := integral_test_det k L x hx
  filter_upwards [large a.natAbs,realize u] with r hr h
  intro hact p
  have hn : (a : ZMod p.val) ≠ 0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p.val).mp hz
    have hdiv : p.val ∣ a.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (hr _ p.property).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hdiv)
  obtain ⟨g,M,c,he,hg⟩ := h hact p hn
  refine ⟨g,((x none : ZMod p.val) * c)^(k+1),fun v => ?_⟩
  rw [hg]
  exact integral_action (k+1) L x M c he v

end Q484.General
