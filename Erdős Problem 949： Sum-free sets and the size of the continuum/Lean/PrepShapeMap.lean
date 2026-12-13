import PrepShape
import PrepMorassParts
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ p q e d : M}
local notation "T(" p ")" => fstM (topCode p)
theorem normMem {f : M → M → M} {df : DefFn2 M f} {X y : M} :
    y ∈ₘ normImg df e X ↔ ∃ x, x ∈ₘ X ∧ f e x = y := mem_imageM _

structure Match (p q e d : M) (g : M → M) : Prop where
  onto : ∀ x, x ∈ₘ T(p) → g x ∈ₘ T(q) ∧ (d ⬝ₘ g x) = (e ⬝ₘ x)
  fix : ∀ x, x ∈ₘ T(p) → x ∈ₘ T(q) → g x = x

theorem match_of_shape (hd : IsInjM d T(q) (omegaM M))
    (hs : shape p e = shape q d)
    (same : ∀ x, x ∈ₘ T(p) → x ∈ₘ T(q) → (e ⬝ₘ x) = (d ⬝ₘ x)) :
    ∃ g, Match p q e d g := by
  have ht := (opairM_inj (opairM_inj (opairM_inj (opairM_inj hs).1).1).2).1
  have h : ∀ x : M, ∃ y, x ∈ₘ T(p) → y ∈ₘ T(q) ∧ (d ⬝ₘ y) = (e ⬝ₘ x) := by
    intro x
    by_cases hx : x ∈ₘ T(p)
    · have hmem : (e ⬝ₘ x) ∈ₘ normImg defFn2_appM e T(p) := normMem.mpr ⟨x,hx,rfl⟩
      rw [ht] at hmem
      obtain ⟨y,hy,he⟩ := normMem.mp hmem
      exact ⟨y,fun _ => ⟨hy,he⟩⟩
    · exact ⟨x,fun h' => (hx h').elim⟩
  choose g hg using h
  exact ⟨g,hg,fun x hx hq => hd.2 _ (hg x hx).1 _ hq ((hg x hx).2.trans (same x hx hq))⟩

variable {g : M → M}

theorem Match.node (m : Match p q e d g) (hp : Valid κ p) (hq : Valid κ q)
    (hd : IsInjM d T(q) (omegaM M)) {X r : M}
    (hx : tagged (nodeCode p) X r)
    (h : normNode e (opairM X r) ∈ₘ normImg defNormNode d (nodeCode q)) :
    ∃ Y, tagged (nodeCode q) Y r ∧ g '' points X = points Y := by
  obtain ⟨z,hz,hz'⟩ := normMem.mp h
  obtain ⟨Y,t,_,rfl⟩ := hq.node_mem hz
  simp only [normNode,fstM_opairM,sndM_opairM] at hz'
  obtain ⟨eq,hr⟩ := opairM_inj hz'
  subst r
  have sx := hp.2.1.2.1 _ hx
  have sy := hq.2.1.2.1 _ hz
  rw [fstM_opairM] at sx sy
  refine ⟨Y,hz,Set.ext fun y => ?_⟩
  constructor
  · rintro ⟨x,hi,rfl⟩
    have mem : (e ⬝ₘ x) ∈ₘ normImg defFn2_appM d Y := eq.symm ▸
      (show (e ⬝ₘ x) ∈ₘ normImg defFn2_appM e X from normMem.mpr ⟨x,hi,rfl⟩)
    obtain ⟨a,ha,he⟩ := normMem.mp mem
    have hg := m.onto x (sx _ hi)
    have ea := hd.2 _ hg.1 _ (sy _ ha) (hg.2.trans he.symm)
    exact ea.symm ▸ ha
  · intro hy
    have mem : (d ⬝ₘ y) ∈ₘ normImg defFn2_appM e X := eq ▸
      (show (d ⬝ₘ y) ∈ₘ normImg defFn2_appM d Y from normMem.mpr ⟨y,hy,rfl⟩)
    obtain ⟨x,hx',he⟩ := normMem.mp mem
    have hg := m.onto x (sx _ hx')
    exact ⟨x,hx',hd.2 _ hg.1 _ (sy _ hy) (hg.2.trans he)⟩
#print axioms Match.node
end E949.Prep.Code
