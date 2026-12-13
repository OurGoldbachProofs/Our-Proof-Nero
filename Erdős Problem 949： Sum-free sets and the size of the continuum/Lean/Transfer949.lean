import Reduction949

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

/-- The inverse image of an internal set under an internal bijection is
internal, and is equinumerous with the original set inside the model. -/
theorem pullback_equinumerous {V R e A : N} (iso : IsBijM e V R) (sub : A ⊆ₘ R) :
    ∃ B : N, B ⊆ₘ V ∧ CardEqM B A ∧ ∀ x : N, x ∈ₘ B ↔ x ∈ₘ V ∧ (e ⬝ₘ x) ∈ₘ A := by
  have defE := DefFn2.fix_left defFn2_appM e
  obtain ⟨B,hB⟩ := sep_exists (Def1.comp_fn defE (Def1.mem_const A)) V
  have into : ∀ x : N, x ∈ₘ B → (e ⬝ₘ x) ∈ₘ A := fun x hx => ((hB x).mp hx).2
  refine ⟨B,fun x hx => ((hB x).mp hx).1,⟨mkFuncM B defE,⟨isFuncM_mkFuncM defE into,?_⟩,?_⟩,hB⟩
  · intro x hx y hy he
    rw [appM_mkFuncM defE into hx,appM_mkFuncM defE into hy] at he
    exact iso.1.2 x ((hB x).mp hx).1 y ((hB y).mp hy).1 he
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := iso.2 y (sub y hy)
    have hb := (hB x).mpr ⟨hx,hy⟩
    exact ⟨x,hb,appM_mkFuncM defE into hb⟩

/-- Transfer a counterexample by an internal additive bijection. The
largeness and disjointness hypotheses both apply to internal sets. -/
theorem negative_of_internal_vector [Nonempty N] (F : CompleteOrderedFieldM N)
    (V S e : N) (add : N → N → N) (iso : IsBijM e V F.R)
    (closed : ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V → add x y ∈ₘ V)
    (map_add : ∀ x, x ∈ₘ V → ∀ y, y ∈ₘ V →
      (e ⬝ₘ add x y) = (F.add ⬝ₘ opairM (e ⬝ₘ x) (e ⬝ₘ y)))
    (sub : S ⊆ₘ V)
    (free : ∀ x, x ∈ₘ S → ∀ y, y ∈ₘ S → ¬ add x y ∈ₘ S)
    (hit : ∀ A : N, A ⊆ₘ V → CardEqM A V → (∀ x, x ∈ₘ A → ¬ x ∈ₘ S) →
      ∃ x, x ∈ₘ A ∧ ∃ y, y ∈ₘ A ∧ add x y ∈ₘ S) :
    Consistent (insert sentence949.not ZFC) := by
  have defE := DefFn2.fix_left defFn2_appM e
  let T := imageM S defE
  have mem : ∀ z : N, z ∈ₘ T ↔ ∃ x, x ∈ₘ S ∧ (e ⬝ₘ x) = z :=
    fun _ => mem_imageM defE
  refine negative_of_internal_hit F T ?_ ?_ ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (mem z).mp hz
    exact appM_mem iso.1.1 (sub x hx)
  · intro a ha b hb hc
    obtain ⟨x,hx,ex⟩ := (mem a.val).mp ha
    obtain ⟨y,hy,ey⟩ := (mem b.val).mp hb
    obtain ⟨z,hz,ez⟩ := (mem (a+b).val).mp hc
    have he : (e ⬝ₘ add x y) = (e ⬝ₘ z) := by
      rw [map_add x (sub x hx) y (sub y hy),ex,ey,ez]
      rfl
    have h := iso.1.2 _ (closed x (sub x hx) y (sub y hy)) z (sub z hz) he
    exact free x hx y hy (h.symm ▸ hz)
  · intro A ha large disj
    obtain ⟨B,hb,count,pre⟩ := pullback_equinumerous iso ha
    have eq : CardEqM B V := cardEqM_trans count
      (cardEqM_trans large (cardEqM_symm ⟨e,iso⟩))
    have avoid : ∀ x, x ∈ₘ B → ¬ x ∈ₘ S := by
      intro x hx hs
      exact disj ⟨e ⬝ₘ x,appM_mem iso.1.1 (hb x hx)⟩ ((pre x).mp hx).2
        ((mem _).mpr ⟨x,hs,rfl⟩)
    obtain ⟨x,hx,y,hy,hxy⟩ := hit B hb eq avoid
    exact ⟨⟨e ⬝ₘ x,appM_mem iso.1.1 (hb x hx)⟩,((pre x).mp hx).2,
      ⟨e ⬝ₘ y,appM_mem iso.1.1 (hb y hy)⟩,((pre y).mp hy).2,
      (mem _).mpr ⟨_,hxy,map_add x (hb x hx) y (hb y hy)⟩⟩

#print axioms pullback_equinumerous
#print axioms negative_of_internal_vector
end E949
