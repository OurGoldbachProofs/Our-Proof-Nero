import Screen949
import DoubleSystem
import PrepSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
  {κ E I R : M} {size group root top branch : M → M}
  {mark : M → M → M} {height closed : M → M}
  {coarse : M → M → M → M} {fine : M → M → M}
  (sys : System κ E I R size group root top branch mark height closed coarse fine)
  {rank : M → M → M}

def hitsRoot (root branch : M → M) (R d : M) (rank : M → M → M) (i x : M) :=
  ∀ a, a ∈ₘ (root i \ₘ R) → ∀ b, b ∈ₘ (branch x \ₘ R) → d ∈ₘ rank a b

theorem defHits (hr : DefFn1 M root) (hb : DefFn1 M branch)
    (R d : M) (h : DefFn2 M rank) : Def2 M (hitsRoot root branch R d rank) := by
  have ha := CH.family_mem_def (hr.comp (DefFn2.fix_right defFn2_sdiffM R))
  have hx := CH.family_mem_def (hb.comp (DefFn2.fix_right defFn2_sdiffM R))
  have order : Def2 M (fun a b => d ∈ₘ rank a b) := by
    have p := Def2.ex_of_def3 (Def3.and h (Def3.of_def1_2 (Def1.of_def2_left d Def2.mem)))
    exact p.iff_of_equiv fun a b => by simp
  have all : Def2 M (fun x a => ∀ b, b ∈ₘ (branch x \ₘ R) → d ∈ₘ rank a b) :=
    Def2.all_of_def3 ((Def3.of_def2_02 hx).imp (Def3.of_def2_12 order))
  exact Def2.all_of_def3 ((Def3.of_def2_02 ha).imp (Def3.of_def2_12 all))

include sys in
theorem earlier_root (h : DefFn2 M rank) (sym : ∀ a b, rank a b = rank b a)
    (strong : Prep.Strong κ (fun x y c => rank x y = c))
    {d : M} (hd : d ∈ₘ succCardM (omegaM M))
    {J : M} (sub : J ⊆ₘ I) (eq : CardEqM J (succCardM (omegaM M))) :
    ∃ i j B, i ∈ₘ J ∧ j ∈ₘ J ∧ i ∈ₘ j ∧ B ⊆ₘ group j ∧
      CardEqM B (size j) ∧ ∀ y, y ∈ₘ B → hitsRoot root branch R d rank i y := by
  have ho := (succCardM_spec (omegaM_isCardinal (M := M))).1.1
  refine screen sys.defGroup (fun j hj => sys.sub j (sub _ hj))
    (fun j hj => sys.card j (sub _ hj)) (fun j hj => sys.reg j (sub _ hj))
    (fun j hj => ((sys.reg j (sub _ hj)).1.1.1.1 _ (sys.large j (sub _ hj))) _
      (succCardM_spec (omegaM_isCardinal (M := M))).2.2.1)
    (fun j hj big => not_cardLeM_of_ord_lt (sys.reg j (sub _ hj)).1.1 (sys.large j (sub _ hj))
      (cardLeM_trans big (cardLeM_of_cardEqM eq)))
    (defHits sys.defRoot sys.defBranch R d h) ?_
  intro f df hf
  obtain ⟨i,j,hi,hj,ne,hc⟩ := delta_cross strong hd R J eq _ (df.comp sys.defBranch)
    (fun i hi => sys.branchSub i (sub _ hi) _ (hf i hi))
    (fun i hi => sys.branchFinite i (sub _ hi) _ (hf i hi))
    (fun i j hi hj ne => sys.cross i j (sub _ hi) (sub _ hj) ne _ (hf i hi) _ (hf j hj))
  have incl : ∀ i, i ∈ₘ J → (root i \ₘ R) ⊆ₘ (branch (f i) \ₘ R) := by
    intro k hk a ha
    obtain ⟨hx,hy⟩ := mem_sdiffM.mp ha
    exact mem_sdiffM.mpr ⟨sys.inBranch k (sub _ hk) _ (hf k hk) _ hx,hy⟩
  rcases ord_trichotomy (isOrdinalM_mem ho (sys.indices _ (sub _ hi)))
      (isOrdinalM_mem ho (sys.indices _ (sub _ hj))) with lt|e|gt
  · refine ⟨i,j,hi,hj,lt,?_⟩
    intro a ha b hb
    obtain ⟨c,_,e,dc⟩ := hc a (incl i hi a ha) b hb
    exact e.symm ▸ dc
  · exact (ne e).elim
  · refine ⟨j,i,hj,hi,gt,?_⟩
    intro a ha b hb
    obtain ⟨c,_,e,dc⟩ := hc b hb a (incl j hj a ha)
    rw [sym a b,e]
    exact dc
#print axioms earlier_root
end E949.Double
