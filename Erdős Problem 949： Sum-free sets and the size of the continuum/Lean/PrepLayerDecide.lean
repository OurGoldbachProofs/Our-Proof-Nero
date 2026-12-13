import PrepLayerAssign
import PrepProduct
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]
    {D θ I : M} {hθ : regularOn θ I}

theorem decide {G : Set M} (hG : IsGenericFilter (slicePoset D hθ) G)
    (seq : IsFuncM θ (domM θ) (ranM θ)) {i x : M}
    (hi : i ∈ₘ I) (hi' : i ∈ₘ domM θ) (hx : x ∈ₘ D) :
    ∃ p ∈ G, ∃ b, opairM x b ∈ₘ (p ⬝ₘ i) := by
  have df := Def1.comp_fn (DefFn1.comp (DefFn2.fix_right defFn2_appM i) defFn1_domM)
    (Def1.const_mem x)
  have dense : IsDenseM (slicePoset D hθ) (sepM (slicePoset D hθ).P df) := by
    refine ⟨sepM_sub df,fun p hp => ?_⟩
    by_cases h : x ∈ₘ domM (p ⬝ₘ i)
    · exact ⟨p,(mem_sepM df).mpr ⟨hp,h⟩,ple_refl _ hp⟩
    let A := insertM x (emptyM M)
    have one : ∀ y, y ∈ₘ A → y = x := fun y hy => (mem_insertM.mp hy).resolve_right (notMem_emptyM _)
    have inf := (hθ i hi).1
    have small : CardLtM A (θ ⬝ₘ i) := by
      rw [← cardM_lt_iff,cardM_eq_self inf.1]
      exact inf.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp (isFiniteM_insert isFiniteM_empty))
    obtain ⟨q,hq,le,vals,_⟩ := assign_layer D hθ seq hi hi' hp
      (fun y hy => (one y hy).symm ▸ hx : A ⊆ₘ D) small
      (fun y hy => by rw [one y hy]; exact h) (inf.2 _ mem_omegaM_zero)
    exact ⟨q,(mem_sepM df).mpr ⟨hq,mem_domM.mpr ⟨_,vals x (mem_insertM.mpr (Or.inl rfl))⟩⟩,le⟩
  obtain ⟨p,hp,h⟩ := hG.generic _ dense
  exact ⟨p,hp,mem_domM.mp ((mem_sepM df).mp h).2⟩

theorem unique {G : Set M} (hG : IsGenericFilter (slicePoset D hθ) G)
    {p q i x b c : M} (hi : i ∈ₘ I) (hp : p ∈ G) (hq : q ∈ G)
    (hb : opairM x b ∈ₘ (p ⬝ₘ i)) (hc : opairM x c ∈ₘ (q ⬝ₘ i)) : b = c := by
  obtain ⟨r,hr,rp,rq⟩ := hG.compat hp hq
  have f := (((mem_slicePoset_iff D hθ).mp (hG.sub_P _ hr)).2 i hi).1
  have lb := ((ple_slicePoset_iff D hθ (hG.sub_P _ hr) (hG.sub_P _ hp)).mp rp) i hi _ hb
  have lc := ((ple_slicePoset_iff D hθ (hG.sub_P _ hr) (hG.sub_P _ hq)).mp rq) i hi _ hc
  exact (appM_eq_of_mem f lb).symm.trans (appM_eq_of_mem f lc)

#print axioms decide
#print axioms unique
end E949.Layer
