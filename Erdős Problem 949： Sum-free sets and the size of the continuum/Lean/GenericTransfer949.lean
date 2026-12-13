import Transfer949
import Generic949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

/-- Generic union and additive transfer. The map e lives in the extension,
whereas the spectra and their addition are specified in the ground model. -/
theorem negative_of_generic_vector
    {s Y : M} (hs : IsFuncM s ℙ.P Y) (V : M) (add : M → M → M)
    (closed : ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V → add x y ∈ₘ V)
    (sub : ∀ p : M, p ∈ₘ ℙ.P → (s ⬝ₘ p) ⊆ₘ V)
    (mono : ∀ p : M, p ∈ₘ ℙ.P → ∀ q : M, q ∈ₘ ℙ.P → ple ℙ q p →
      ∀ x : M, x ∈ₘ (s ⬝ₘ p) → x ∈ₘ (s ⬝ₘ q))
    (free : ∀ p : M, p ∈ₘ ℙ.P → ∀ x : M, x ∈ₘ (s ⬝ₘ p) →
      ∀ y : M, y ∈ₘ (s ⬝ₘ p) → ¬ add x y ∈ₘ (s ⬝ₘ p))
    (F : CompleteOrderedFieldM (ForcingExt ℙ hG)) (e : ForcingExt ℙ hG)
    (iso : IsBijM e (embedG ℙ hG V) F.R)
    (map_add : ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V →
      (e ⬝ₘ embedG ℙ hG (add x y)) =
        (F.add ⬝ₘ opairM (e ⬝ₘ embedG ℙ hG x) (e ⬝ₘ embedG ℙ hG y)))
    (hit : ∀ A : ForcingExt ℙ hG, A ⊆ₘ embedG ℙ hG V →
      CardEqM A (embedG ℙ hG V) →
      (∀ x, x ∈ₘ A → ¬ x ∈ₘ genericSpectrum ℙ hG s) →
      ∃ x y : M, embedG ℙ hG x ∈ₘ A ∧ embedG ℙ hG y ∈ₘ A ∧
        embedG ℙ hG (add x y) ∈ₘ genericSpectrum ℙ hG s) :
    Consistent (insert sentence949.not ZFC) := by
  let op := fun a b : ForcingExt ℙ hG =>
    invFuncM e F.R ⬝ₘ (F.add ⬝ₘ opairM (e ⬝ₘ a) (e ⬝ₘ b))
  have spec : ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V →
      op (embedG ℙ hG x) (embedG ℙ hG y) = embedG ℙ hG (add x y) := by
    intro x hx y hy
    unfold op
    rw [← map_add x hx y hy]
    exact appM_invFuncM_left iso ((embedG_mem_iff ℙ hG).mpr (closed x hx y hy))
  have sub_ext : genericSpectrum ℙ hG s ⊆ₘ embedG ℙ hG V := by
    intro z hz
    obtain ⟨p,hp,x,hx,rfl⟩ := (mem_genericSpectrum ℙ hG hs z).mp hz
    exact (embedG_mem_iff ℙ hG).mpr (sub p (hG.sub_P p hp) x hx)
  refine negative_of_internal_vector F (embedG ℙ hG V) (genericSpectrum ℙ hG s)
    e op iso ?_ ?_ sub_ext ?_ ?_
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hb
    rw [spec x hx y hy]
    exact (embedG_mem_iff ℙ hG).mpr (closed x hx y hy)
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp ha
    obtain ⟨y,hy,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp hb
    rw [spec x hx y hy]
    exact map_add x hx y hy
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp (sub_ext a ha)
    obtain ⟨y,hy,rfl⟩ := (mem_embedG_iff ℙ hG _ _).mp (sub_ext b hb)
    rw [spec x hx y hy]
    exact generic_free ℙ hG hs mono add free x y ha hb
  · intro A hA eq disj
    obtain ⟨x,y,hx,hy,hxy⟩ := hit A hA eq disj
    have hvx := (embedG_mem_iff ℙ hG).mp (hA _ hx)
    have hvy := (embedG_mem_iff ℙ hG).mp (hA _ hy)
    exact ⟨_,hx,_,hy,by rw [spec x hvx y hvy]; exact hxy⟩

#print axioms negative_of_generic_vector
end E949
