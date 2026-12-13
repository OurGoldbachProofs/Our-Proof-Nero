import EncAtlas
import EncColorPull
import EncAffineImage

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))
    {n E K L S f : M} {k : ℕ}
    (e : Fin k ≃ members n) (e' : Fin k ≃ members E)
    (agree : ∀ i, (f ⬝ₘ enumIdx e i) = enumIdx e' i)

include agree in
theorem pullVec_finiteEncode (x : Syntax949.Space k) :
    pullVec n f (ratSetM F) (finiteEncode F e' x) = finiteEncode F e x := by
  apply extM
  intro t
  constructor
  · intro h
    obtain ⟨i,hi,b,_,rfl⟩ := mem_prodM.mp ((pullVec_iff _ _ _ _ _).mp h).1
    have h' := (pullVec_pair.mp h).2
    obtain ⟨j,rfl⟩ := (Set.ext_iff.mp (enum_range e) i).mpr hi
    rw [agree] at h'
    obtain ⟨l,hl,he⟩ := (Set.ext_iff.mp (finiteGraph F e' x) _).mp h'
    have h0 := opairM_inj he
    have jl := enum_inj e' h0.1
    subst l
    apply (Set.ext_iff.mp (finiteGraph F e x) _).mpr
    exact ⟨j,hl,congrArg (opairM (enumIdx e j)) h0.2⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := (Set.ext_iff.mp (finiteGraph F e x) _).mp h
    apply pullVec_pair.mpr
    refine ⟨⟨(e j).property,rat_mem F _⟩,?_⟩
    rw [agree]
    exact (Set.ext_iff.mp (finiteGraph F e' x) _).mpr ⟨j,hj,rfl⟩

include wf agree in
theorem pullSpec_sub (hs : S ⊆ₘ vectors E (ratSetM F) (rat F 0)) :
    pullSpec n f (ratSetM F) S ⊆ₘ vectors n (ratSetM F) (rat F 0) := by
  intro v hv
  obtain ⟨y,hy,rfl⟩ := pullSpec_iff.mp hv
  obtain ⟨x,rfl⟩ := ((finitePresentation F wf e' (subM_refl E)).rep y).mp (hs y hy)
  change pullVec n f (ratSetM F) (finiteEncode F e' x) ∈ₘ _
  rw [pullVec_finiteEncode F e e' agree]
  exact (finitePresentation F wf e (subM_refl n)).mem x

include wf agree in
theorem pullSpec_decode (subN : n ⊆ₘ L) (subE : E ⊆ₘ K)
    (hs : S ⊆ₘ vectors E (ratSetM F) (rat F 0)) :
    decode (finitePresentation F wf e subN) (pullSpec n f (ratSetM F) S) =
      decode (finitePresentation F wf e' subE) S := by
  ext x
  change finiteEncode F e x ∈ₘ pullSpec n f (ratSetM F) S ↔ finiteEncode F e' x ∈ₘ S
  rw [pullSpec_iff]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨a,ha⟩ := ((finitePresentation F wf e' subE).rep y).mp (hs y hy)
    change finiteEncode F e' a = y at ha
    rw [← ha,pullVec_finiteEncode F e e' agree] at he
    have ax : a = x := (finitePresentation F wf e subN).inj he
    rwa [← ax,ha]
  · intro hx
    exact ⟨_,hx,pullVec_finiteEncode F e e' agree x⟩

#print axioms pullSpec_sub
#print axioms pullSpec_decode
end E949.Enc.Colors
