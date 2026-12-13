import EncAddGraph
import EncVectorInternal
import EncRat

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}
    {idx : ι → M} {r : ℚ → M} {K E Q z : M} {f : M → M → M}

theorem read_outside {v : M} {x : ι → ℚ} (hv : members v = Graph idx r x)
    {a : M} (ha : a ∉ Set.range idx) : readAt z v a = z := by
  have no : ¬ a ∈ₘ domM v := by
    intro h
    obtain ⟨b,hb⟩ := mem_domM.mp h
    obtain ⟨i,_,he⟩ := (Set.ext_iff.mp hv _).mp hb
    exact ha ⟨i,(opairM_inj he).1.symm⟩
  simp [readAt,no]

theorem sparse_restrict (sub : E ⊆ₘ K) (hf : DefFn2 M f) {p : M}
    (zero : ∀ i : M, ¬ i ∈ₘ E → f p i = z) :
    sparse K Q z hf p = sparse E Q z hf p := by
  apply extM
  intro w
  rw [mem_sparse,mem_sparse]
  constructor
  · rintro ⟨i,_,hb,hn,he⟩
    exact ⟨i,Classical.byContradiction fun h => hn (zero i h),hb,hn,he⟩
  · rintro ⟨i,hi,hb,hn,he⟩
    exact ⟨i,sub _ hi,hb,hn,he⟩

theorem add_local (sub : E ⊆ₘ K) (ki : Set.range idx = members E)
    (hf : DefFn2 M f) (hz : f z z = z) {v w : M} {x y : ι → ℚ}
    (hv : members v = Graph idx r x) (hw : members w = Graph idx r y) :
    vectorAdd K Q z hf v w = vectorAdd E Q z hf v w := by
  unfold vectorAdd
  apply sparse_restrict sub
  intro i hi
  have hout : i ∉ Set.range idx := fun h => hi ((Set.ext_iff.mp ki _).mp h)
  simp only [fstM_opairM,sndM_opairM,read_outside hv hout,read_outside hw hout,hz]

theorem scale_local (sub : E ⊆ₘ K) (ki : Set.range idx = members E)
    (hf : DefFn2 M f) {a : M} (hz : f a z = z) {v : M} {x : ι → ℚ}
    (hv : members v = Graph idx r x) :
    vectorScale K Q z hf a v = vectorScale E Q z hf a v := by
  unfold vectorScale
  apply sparse_restrict sub
  intro i hi
  have hout : i ∉ Set.range idx := fun h => hi ((Set.ext_iff.mp ki _).mp h)
  simp only [fstM_opairM,sndM_opairM,read_outside hv hout,hz]

variable (F : CompleteOrderedFieldM M) (wf : WellFounded (L_ZFC.Mem (M := M)))

noncomputable def presentation (wf : WellFounded (L_ZFC.Mem (M := M))) (idx : ι → M) (hi : Function.Injective idx)
    (ki : Set.range idx = members K) : Iso.Presentation M (ι →₀ ℚ) where
  U := vectors K (ratSetM F) (rat F 0)
  e := encode idx (rat F)
  inj := encode_injective hi (rat_inj F)
  rep := vectors_iff wf hi (rat_inj F) ki (rat_range F wf)
  add := vectorAdd K (ratSetM F) (rat F 0) (def_ratAdd F)
  definable := def_vectorAdd _ _ _ _
  law x y :=
    graph_unique idx (rat F)
      (vectorAdd_graph ki (rat_range F wf) hi (rat_inj F) (def_ratAdd F) (rat_add F)
        (members_encode idx (rat F) x) (members_encode idx (rat F) y))
      (members_encode idx (rat F) (x+y))

include wf in
theorem scale_encode (hi : Function.Injective idx) (ki : Set.range idx = members E)
    (sub : E ⊆ₘ K) (a : ℚ) (x : ι →₀ ℚ) :
    vectorScale K (ratSetM F) (rat F 0) (def_ratMul F) (rat F a) (encode idx (rat F) x)
      = encode idx (rat F) (a • x) := by
  rw [scale_local sub ki _ (show ratMul F (rat F a) (rat F 0) = rat F 0 by
    rw [rat_mul,mul_zero]) (members_encode idx (rat F) x)]
  exact graph_unique idx (rat F)
    (vectorScale_graph ki (rat_range F wf) hi (rat_inj F) (def_ratMul F) (rat_mul F) a
      (members_encode idx (rat F) x))
    (members_encode idx (rat F) (a • x))

#print axioms presentation
#print axioms scale_encode
end E949.Enc
