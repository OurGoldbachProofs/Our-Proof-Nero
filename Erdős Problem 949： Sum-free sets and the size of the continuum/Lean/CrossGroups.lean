import ChooseLeaves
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

def LeafAt (κ R : M) (height : M → M) (rank : M → M → M)
    (cover : M → M → M → Prop) (m k : M) :=
  ∀ (A B : M) (a b : M → M) (d : M), CardLeM k A → CardLtM k B →
      DefFn1 M a → DefFn1 M b → (∀ i, i ∈ₘ A → a i ⊆ₘ κ) → (∀ j, j ∈ₘ B → b j ⊆ₘ κ) →
      Prep.Blocks A a → Prep.Blocks B b → Prep.High A a height m → Prep.High B b height m →
      (∀ i j, i ∈ₘ A → j ∈ₘ B → ∀ x, x ∈ₘ a i → ¬ x ∈ₘ b j) →
      d ∈ₘ succCardM (omegaM M) →
      ∃ i j, i ∈ₘ A ∧ j ∈ₘ B ∧ ∀ x, x ∈ₘ a i → ∀ y, y ∈ₘ b j →
        (∀ z, z ∈ₘ R → cover x y z) ∧ ∃ c, rank x y = c ∧ d ∈ₘ c

include sys in
theorem screen_pair (heightOrd : ∀ u, u ∈ₘ κ → IsOrdinalM (height u))
    (hr : DefFn2 M rank) (rankOrd : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → IsOrdinalM (rank x y)) (sym : ∀ a b, rank a b = rank b a)
    (strong : Prep.Strong κ (fun x y c => rank x y = c))
    {cover : M → M → M → Prop} {d m k : M}
    (hd : d ∈ₘ succCardM (omegaM M)) (hk : IsRegularCardM k)
    (L : LeafAt κ R height rank cover m k)
    (sufficient : ∀ i, i ∈ₘ I → m ∈ₘ i ∧ k ∈ₘ size i)
    (late : ∃ J : M, J ⊆ₘ I ∧ CardEqM J (succCardM (omegaM M)) ∧
      ∀ i, i ∈ₘ J → ∀ j, j ∈ₘ J → i ∈ₘ j →
      ∃ A : M, A ⊆ₘ group i ∧ CardEqM A (size i) ∧
      ∀ x, x ∈ₘ A → ∀ y, y ∈ₘ (root j \ₘ R) →
        ∃ c, rank (mark (root i) x) y = c ∧ top j ⊆ₘ c) :
    ∃ i j x y, i ∈ₘ I ∧ j ∈ₘ I ∧ i ∈ₘ j ∧ x ∈ₘ group i ∧ y ∈ₘ group j ∧
      hitsRoot root branch R d rank i y ∧
      (∀ b, b ∈ₘ (branch y \ₘ R) → top j ⊆ₘ rank (mark (root i) x) b) ∧
      (∀ z, z ∈ₘ R → cover (mark (root i) x) (mark (root j) y) z) ∧
      (∀ a, a ∈ₘ (branch x \ₘ root i) → ∀ b, b ∈ₘ (branch y \ₘ root j) →
        top j ∈ₘ rank a b) := by
  obtain ⟨J,sub,eq,late⟩ := late
  obtain ⟨i,j,B,hi,hj,ij,b,cb,good⟩ := earlier_root sys hr sym strong hd sub eq
  obtain ⟨A,a,ca,ok⟩ := late i hi j hj ij
  obtain ⟨x,y,hx,hy,all⟩ := choose_leaves sys heightOrd hk L sufficient
    (sub i hi) (sub j hj) ij a b ca cb
  have mx := sys.marked i (sub i hi) x (a x hx)
  have my := sys.marked j (sub j hj) y (b y hy)
  refine ⟨i,j,x,y,sub i hi,sub j hj,ij,a x hx,b y hy,good y hy,?_,
    (all _ mx _ my).1,fun u hu v hv => (all u hu v hv).2⟩
  intro v hv
  by_cases h : v ∈ₘ root j
  · obtain ⟨c,e,hc⟩ := ok x hx v (mem_sdiffM.mpr ⟨h,(mem_sdiffM.mp hv).2⟩)
    rw [e]; exact hc
  · have h' := (all _ mx v (mem_sdiffM.mpr ⟨(mem_sdiffM.mp hv).1,h⟩)).2
    exact (show IsOrdinalM (rank (mark (root i) x) v) from
      rankOrd _ (sys.branchSub i (sub _ hi) x (a x hx) _ (mem_sdiffM.mp mx).1) _ (sys.branchSub j (sub _ hj) y (b y hy) _ (mem_sdiffM.mp hv).1)).1 _ h'
#print axioms screen_pair
end E949.Double
