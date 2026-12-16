import Q473Plus.Effect.FrameSearch
import Q473Plus.Effect.RationalCode
namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {k R I : Type} [Field k] {K : Type} [Field K] [Algebra K k]

theorem Formula.conjugate (σ : k ≃ₐ[K] k) (c : R → k) (hc : ∀ r, σ (c r) = c r)
    (x : I → k) (f : Formula R I) :
    σ (aeval x (f.poly c)) = aeval (σ ∘ x) (f.poly c) := by
  induction f <;> simp_all [Formula.poly]

theorem Test.conjugate (σ : k ≃ₐ[K] k) (c : R → k) (hc : ∀ r, σ (c r) = c r)
    (x : I → k) (f : Test R I) :
    f.holds c (σ ∘ x) ↔ f.holds c x := by
  induction f with
  | zero p =>
    rw [Test.holds, Test.holds, ← Formula.conjugate σ c hc x p]
    exact map_eq_zero_iff σ σ.injective
  | neg a ha => exact not_congr ha
  | conj a b ha hb => exact and_congr ha hb
  | disj a b ha hb => exact or_congr ha hb

theorem Joint.conjugate {P X U : Type} (σ : k ≃ₐ[K] k) (c : R → k) (hc : ∀ r, σ (c r) = c r)
    (a : Test R (P ⊕ X ⊕ U)) (p : P → k) (x : X → k)
    (h : relation a c p x) : relation a c (σ ∘ p) (σ ∘ x) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨σ ∘ w,?_⟩
  have eq : Sum.elim (σ ∘ p) (Sum.elim (σ ∘ x) (σ ∘ w)) =
      σ ∘ Sum.elim p (Sum.elim x w) := by
    funext i
    rcases i with i | i | i <;> rfl
  rw [eq, Test.conjugate σ c hc]
  exact hw

theorem rational_orbits {p : ℕ} {Y : Type*} [CharZero k]
    (F : IntermediateField (IntermediateField.adjoin ℚ (∅ : Set k)) k)
    [IsGalois F k] (c : R → k) (hc : ∀ r, c r ∈ F)
    {valid : (Fin p → k) → Prop} {orbit : (Fin p → k) → (Fin p → k) → Prop}
    {A : PresentationCode R p} (ok : acceptable c valid orbit A)
    (present : Y → Fin p → k) (hp : ∀ y, valid (present y))
    (distinct : ∀ y z, orbit (present y) (present z) → y = z)
    (fixed : ∀ y (σ : k ≃ₐ[F] k), orbit (σ ∘ present y) (present y)) :
    ∃ x : Y → Fin A.1 → k, Function.Injective x ∧
      (∀ y, A.2.2.1.holds c (x y)) ∧ ∀ y i, x y i ∈ F := by
  unfold acceptable at ok
  choose x hx using fun y => ok.full _ (hp y)
  refine ⟨x,fun y z eq => distinct y z ((ok.separates _ _ _ _ (hx y) (hx z)).mp eq),
    fun y => ok.target _ _ (hx y),?_⟩
  intro y i
  have stable (σ : k ≃ₐ[F] k) (q : Fin p → k) (v : Fin A.1 → k) :=
    Joint.conjugate σ c (fun r => σ.commutes (⟨c r,hc r⟩ : F)) A.2.2.2 q v
  obtain ⟨w,hw⟩ := rational_code (fun (σ : k ≃ₐ[F] k) q => σ ∘ q)
    ok.separates stable (present y) (fixed y) (x y) (hx y)
  rw [← hw]
  exact (w i).property

end Q473Plus.Effect.Atlas
