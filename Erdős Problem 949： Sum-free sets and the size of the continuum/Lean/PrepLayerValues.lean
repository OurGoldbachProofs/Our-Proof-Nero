import PrepLayerGeneric
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
  (P : ForcingPoset M) (K : M) {θ I : M} (hθ : regularOn θ I)
  {G : Set M} (hG : IsGenericFilter (prodPoset P (slicePoset (K ×ₘ K) hθ)) G)

variable (seq : IsFuncM θ (domM θ) (ranM θ)) (hi : I ⊆ₘ domM θ)
    {f : ForcingExt (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG}
    (hf : ∀ p q, opairM p q ∈ G → ∀ i, i ∈ₘ I → ∀ x b, opairM x b ∈ₘ (q ⬝ₘ i) →
        (f ⬝ₘ embedG (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG (opairM i x)) = embedG (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG b)
include seq hi hf

theorem values (i : M) (hiI : i ∈ₘ I) (x : M) (hx : x ∈ₘ K) (y : M) (hy : y ∈ₘ K) :
    (f ⬝ₘ embedG (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG (opairM i (opairM x y))) ∈ₘ embedG (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG (θ ⬝ₘ i) := by
  have proj := isGenericFilter_projRightG hG
  obtain ⟨q,hq,b,hb⟩ := decide proj seq hiI (hi i hiI) (opairM_mem_prodM.mpr ⟨hx,hy⟩)
  have c := ((mem_slicePoset_iff _ hθ).mp (proj.sub_P _ hq)).2 i hiI
  obtain ⟨p,hp⟩ := hq
  rw [hf p q hp i hiI _ b hb]
  exact (embedG_mem_iff (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG).mpr (opairM_mem_prodM.mp (c.1.1 _ hb)).2

theorem values_ext (i : ForcingExt (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG) (hiI : i ∈ₘ embedG (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG I)
    (x : ForcingExt (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG) (hx : x ∈ₘ embedG (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG K) (y : ForcingExt (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG) (hy : y ∈ₘ embedG (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG K) :
    (f ⬝ₘ opairM i (opairM x y)) ∈ₘ (embedG (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG θ ⬝ₘ i) := by
  obtain ⟨i',hj,rfl⟩ := (mem_embedG_iff (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG _ _).mp hiI
  obtain ⟨x',hx',rfl⟩ := (mem_embedG_iff (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG _ _).mp hx
  obtain ⟨y',hy',rfl⟩ := (mem_embedG_iff (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG _ _).mp hy
  rw [← embedG_opairM, ← embedG_opairM, embedG_appM (prodPoset P (slicePoset (K ×ₘ K) hθ)) hG seq (hi _ hj)]
  exact values P K hθ hG seq hi hf _ hj _ hx' _ hy'

#print axioms values_ext
end E949.Layer

