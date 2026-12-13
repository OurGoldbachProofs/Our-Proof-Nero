import CHClosure
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Iso
variable {N : Type*} [L_ZFC.Structure N] [N ⊨ ZFC]

theorem projection_bound (H : N) (f : N → N) (hf : DefFn1 N f) :
    CardLeM (imageM H hf) H := by
  have into : ∀ x, x ∈ₘ H → f x ∈ₘ imageM H hf :=
    fun x hx => (mem_imageM hf).mpr ⟨x,hx,rfl⟩
  apply cardLeM_of_surj (isFuncM_mkFuncM hf into)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (mem_imageM hf).mp hy
  exact ⟨x,hx,appM_mkFuncM hf into hx⟩

theorem outside_projection {κ μ V H : N} (hk : IsCardinalM κ) (hμ : μ ∈ₘ κ)
    (he : CardEqM κ V) (hh : CardLeM H μ) (f : N → N) (hf : DefFn1 N f) :
    ∃ v : N, v ∈ₘ V ∧ ∀ z, z ∈ₘ H → f z ≠ v := by
  classical
  by_contra no
  have sub : V ⊆ₘ imageM H hf := by
    intro v hv
    apply (mem_imageM hf).mpr
    by_contra h
    exact no ⟨v,hv,fun z hz e => h ⟨z,hz,e⟩⟩
  exact not_cardLeM_of_ord_lt hk hμ (cardLeM_trans (cardLeM_of_cardEqM he)
    (cardLeM_trans (cardLeM_of_subM sub) (cardLeM_trans (projection_bound H f hf) hh)))

theorem prefix_bound {f κ U i μ : N} (hf : IsFuncM f κ (powersetM U)) (hi : i ⊆ₘ κ)
    (hμ : IsInfCardinalM μ) (size : CardLeM i μ)
    (each : ∀ j, j ∈ₘ i → CardLeM (f ⬝ₘ j) μ) :
    CardLeM (sUnionM (ranM (restrictM f i))) μ := by
  have defF := DefFn2.fix_left defFn2_appM f
  have sub : ranM (restrictM f i) ⊆ₘ imageM i defF := by
    intro z hz
    obtain ⟨j,hj⟩ := mem_ranM.mp hz
    have hji := (opairM_mem_prodM.mp ((isFuncM_restrict hf hi).1 _ hj)).1
    exact (mem_imageM defF).mpr ⟨j,hji,appM_eq_of_mem hf (mem_restrictM.mp hj).1⟩
  apply cardLeM_sUnion hμ (cardLeM_trans (cardLeM_of_subM sub)
    (cardLeM_trans (projection_bound i _ defF) size))
  intro z hz
  obtain ⟨j,hj,rfl⟩ := (mem_imageM defF).mp (sub z hz)
  exact each j hj

theorem smaller_bound {κ i : N} (hk : IsCardinalM κ) (hu : omegaM N ∈ₘ κ)
    (hi : i ∈ₘ κ) : ∃ μ : N, IsInfCardinalM μ ∧ μ ∈ₘ κ ∧ CardLeM i μ := by
  have ci := cardM_isCardinal i
  have lt : cardM i ∈ₘ κ := by
    have h : CardLtM i κ := ⟨cardLeM_of_subM (hk.1.1 _ hi),fun e =>
      not_cardLeM_of_ord_lt hk hi (cardLeM_of_cardEqM (cardEqM_symm e))⟩
    simpa only [cardM_eq_self hk] using cardM_lt_iff.mpr h
  have count := cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq i))
  have ho : IsCardinalM (omegaM N) := omegaM_isCardinal
  rcases ord_trichotomy ci.1 ho.1 with h|h|h
  · exact ⟨_,⟨ho,subM_refl _⟩,hu,cardLeM_trans count (cardLeM_of_subM (ho.1.1 _ h))⟩
  · exact ⟨_,⟨ho,subM_refl _⟩,hu,h ▸ count⟩
  · exact ⟨_,⟨ci,ci.1.1 _ h⟩,lt,count⟩

#print axioms prefix_bound
#print axioms smaller_bound
#print axioms outside_projection
end E949.Iso
