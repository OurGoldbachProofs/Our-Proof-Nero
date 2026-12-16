import Q473Plus.LogCard

namespace Q473Plus
open Filter Q473.Main Q473.Fields Q473.Variety

theorem logLaw_congr {f g : ℕ → ℝ} (hf : LogLaw f) (eq : ∀ᶠ h in atTop, g h = f h) :
    LogLaw g := by
  obtain ⟨s,q,b,hq,hb,h⟩ := hf
  refine ⟨s,q,b,hq,hb,?_⟩
  filter_upwards [eq,h] with n e a
  exact e.trans a

theorem primary_log_law {p : ℕ} (hp : p.Prime) {N : Type} [Fintype N]
    {X : ℕ → Type*} [∀ h, AddCommGroup (X h)]
    (a : ℕ → N → ℕ) (r : N → ℚ) (b : N → ℕ → ℚ)
    {q : ℕ} (hq : 0 < q) (per : ∀ j, Function.Periodic (b j) q)
    (law : ∀ᶠ h in atTop, Nonempty (X h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
        ∀ j, (a h j : ℚ) = r j * 2^h + b j h) :
    LogLaw (fun h => Real.log (Nat.card (X h))) := by
  letI : Fact p.Prime := ⟨hp⟩
  apply logLaw_congr (sum_log_law (fun j h => Real.log (Nat.card (ZMod (p ^ a h j))))
    (fun j => log_cyclic_law hp (r := r j) hq (b j) (per j) (law.mono (fun _ he => he.2 j))))
  filter_upwards [law] with n hn
  obtain ⟨e⟩ := hn.1
  rw [Nat.card_congr e.toEquiv]
  exact log_card_pi _

def layerProduct {P : Type*} {M : P → Type*} [∀ p, AddCommGroup (M p)]
    (F : ∀ p, ℕ → AddSubgroup (M p)) (h : ℕ) :
    productLayers F h ≃ (∀ p, F p h) where
  toFun x p := ⟨x.val p,x.property p⟩
  invFun y := ⟨fun p => (y p).val,fun p => (y p).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Q473Plus
