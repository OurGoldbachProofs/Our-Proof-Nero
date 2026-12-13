import EncGoodLow
import IsoCode
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Ranked E949.History
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M} {a : M} {X : Frame α}

def GoodM (add : M → M → M) (a : M) : Prop :=
  (∀ x, x ∈ₘ fSpec a → ∃ y, y ∈ₘ fSpec a ∧ add x y = emptyM M) ∧
  (∀ x, x ∈ₘ fSpec a → ∀ y, y ∈ₘ fSpec a → ¬ add x y ∈ₘ fSpec a) ∧
  (∀ x, x ∈ₘ fSpec a → ∀ y, y ∈ₘ fSpec a → ∀ w, w ∈ₘ fSpec a →
    add y w = emptyM M → ∀ j, j ∈ₘ domM x → lowDom a (domM (add x w)) j →
    ∃ z, z ∈ₘ fSpec a ∧ add z z = add x y)

set_option maxHeartbeats 2000000 in
theorem def_goodM {add : M → M → M} (had : DefFn2 M add) : Def1 M (GoodM add) := by
  unfold GoodM fSpec
  repeat' first
    | exact Def1.false
    | apply comp₃ def_lowDom
    | apply Def1.and
    | apply all_def
    | apply ex_def
    | apply Def1.imp
    | apply Def1.not
    | apply comp₂ Def2.mem
    | apply DefFn1.eq_fn
    | apply DefFn1.comp _ defFn1_fstM
    | apply DefFn1.comp _ defFn1_sndM
    | apply DefFn1.comp _ defFn1_domM
    | apply DefFn1.comp2 _ _ had
    | exact id_def
    | exact DefFn1.const _

theorem goodM_iff (r : FrameRep ord rat a X) (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (zero : ord ⊥ = emptyM M) (A : Iso.Presentation M (X.coord → ℚ))
    (graph : ∀ x, members (A.e x) = Graph r.lab rat x) :
    GoodM A.add a ↔ Good (full X) := by
  have spec : ∀ v, v ∈ₘ fSpec a ↔ ∃ x ∈ X.spectrum, A.e x = v := by
    intro v
    rw [r.spec]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x,hx,graph_unique r.lab rat (graph x) h⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,graph x⟩
  have mem : ∀ x, A.e x ∈ₘ fSpec a ↔ x ∈ X.spectrum := by
    intro x
    rw [spec]
    constructor
    · rintro ⟨y,hy,e⟩
      exact (A.inj e) ▸ hy
    · exact fun h => ⟨x,h,rfl⟩
  have ez : A.e 0 = emptyM M := by
    apply extM
    intro i
    rw [show i ∈ₘ A.e 0 ↔ i ∈ Graph r.lab rat 0 from Set.ext_iff.mp (graph 0) i]
    simp [Graph,notMem_emptyM]
  have neg : ∀ x y, A.add (A.e x) (A.e y) = emptyM M ↔ y = -x := by
    intro x y
    rw [A.law,← ez,A.inj.eq_iff]
    constructor
    · intro e; exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    · rintro rfl; exact add_neg_cancel _
  have dom : ∀ x i, i ∈ₘ domM (A.e x) ↔ ∃ k, x k ≠ 0 ∧ r.lab k = i :=
    fun x i => mem_dom_graph r.inj (graph x) i
  have low : ∀ x j, lowDom a (domM (A.e x)) (r.lab j) ↔ rank X.ht X.pair (nz x) < X.ht j :=
    fun x j => lowDom_iff r lo zero (fun i => by simp only [dom,mem_nz]) j
  change GoodM A.add a ↔ (∀ v ∈ X.spectrum, -v ∈ X.spectrum) ∧
    (∀ v ∈ X.spectrum, ∀ w ∈ X.spectrum, v+w ∉ X.spectrum) ∧ MidRule X.ht X.pair X.spectrum
  rw [trigger_rule]
  constructor
  · rintro ⟨sym,free,mid⟩
    have sy : ∀ x ∈ X.spectrum, -x ∈ X.spectrum := by
      intro x hx
      obtain ⟨y,hy,e⟩ := sym _ ((mem x).mpr hx)
      obtain ⟨v,hv,rfl⟩ := (spec y).mp hy
      rwa [(neg _ _).mp e] at hv
    refine ⟨sy,?_,?_⟩
    · intro x hx y hy h
      apply free _ ((mem _).mpr hx) _ ((mem _).mpr hy)
      rwa [A.law,mem]
    · intro x hx y hy h
      obtain ⟨j,hj,hlo⟩ := (trigger_iff _ _ _ _).mp h
      have hd := (dom x (r.lab j)).mpr ⟨j,hj,rfl⟩
      obtain ⟨z,hz,e⟩ := mid _ ((mem _).mpr hx) _ ((mem _).mpr hy)
        _ ((mem _).mpr (sy y hy)) ((neg _ _).mpr rfl) _ hd
        (by rw [A.law,← sub_eq_add_neg,low]; exact hlo)
      obtain ⟨u,hu,rfl⟩ := (spec z).mp hz
      rw [A.law,A.law] at e
      exact ⟨u,hu,A.inj e⟩
  · rintro ⟨sy,free,mid⟩
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨v,hv,rfl⟩ := (spec _).mp hx
      exact ⟨_,(mem _).mpr (sy _ hv),(neg _ _).mpr rfl⟩
    · intro x hx y hy
      obtain ⟨v,hv,rfl⟩ := (spec _).mp hx
      obtain ⟨w,hw,rfl⟩ := (spec _).mp hy
      rw [A.law,mem]
      exact free _ hv _ hw
    · intro x hx y hy w hw e j hj hl
      obtain ⟨v,hv,rfl⟩ := (spec _).mp hx
      obtain ⟨u,hu,rfl⟩ := (spec _).mp hy
      obtain ⟨t,_,rfl⟩ := (spec _).mp hw
      obtain ⟨i,hi,rfl⟩ := (dom _ _).mp hj
      rw [(neg _ _).mp e,A.law,← sub_eq_add_neg,low] at hl
      obtain ⟨z,hz,he⟩ := mid _ hv _ hu ((trigger_iff _ _ _ _).mpr ⟨i,hi,hl⟩)
      exact ⟨A.e z,(mem _).mpr hz,by rw [A.law,A.law,he]⟩

#print axioms goodM_iff
#print axioms def_goodM
end
end E949.Enc
