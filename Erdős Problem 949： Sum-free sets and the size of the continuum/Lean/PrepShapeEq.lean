import PrepShapeMap
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ p q e d : M}
local notation "T(" p ")" => fstM (topCode p)

private theorem recover_img {f : M → M → M} {df : DefFn2 M f} {X Y : M}
    (eq : normImg df e X = normImg df d Y)
    (inj : ∀ x, x ∈ₘ X → ∀ y, y ∈ₘ Y → f e x = f d y → x = y) : X = Y := by
  apply extM
  intro x
  constructor
  · intro hx
    have h : f e x ∈ₘ normImg df e X := normMem.mpr ⟨x,hx,rfl⟩
    rw [eq] at h
    obtain ⟨y,hy,he⟩ := normMem.mp h
    rwa [inj _ hx _ hy he.symm]
  · intro hx
    have h : f d x ∈ₘ normImg df d Y := normMem.mpr ⟨x,hx,rfl⟩
    rw [←eq] at h
    obtain ⟨y,hy,he⟩ := normMem.mp h
    rwa [← inj _ hy _ hx he]

theorem shape_eq (hp : Valid κ p) (hq : Valid κ q)
    (he : IsInjM e T(p) (omegaM M)) (hd : IsInjM d T(q) (omegaM M))
    (hs : shape p e = shape q d)
    (same : ∀ x, x ∈ₘ T(p) → x ∈ₘ T(q) → (e ⬝ₘ x) = (d ⬝ₘ x))
    (sub : T(p) ⊆ₘ T(q)) : p=q := by
  obtain ⟨ha,hr⟩ := opairM_inj hs
  obtain ⟨hb,hedge⟩ := opairM_inj ha
  obtain ⟨hc,hv⟩ := opairM_inj hb
  obtain ⟨hn,hsd⟩ := opairM_inj hc
  obtain ⟨ht,hvert⟩ := opairM_inj hv
  have inj : ∀ x, x ∈ₘ T(p) → ∀ y, y ∈ₘ T(q) → (e ⬝ₘ x) = (d ⬝ₘ y) → x = y :=
    fun x hx y hy h => hd.2 x (sub x hx) y hy ((same _ hx (sub x hx)).symm.trans h)
  have top := recover_img ht inj
  have nodes : ∀ a, a ∈ₘ nodeCode p → ∀ b, b ∈ₘ nodeCode q →
      normNode e a = normNode d b → a = b := by
    intro a h1 b h2 h
    have s := hp.2.1.2.1 a h1
    have t := hq.2.1.2.1 b h2
    obtain ⟨X,r,_,rfl⟩ := hp.node_mem h1
    obtain ⟨Y,u,_,rfl⟩ := hq.node_mem h2
    simp only [normNode,fstM_opairM,sndM_opairM] at s t h
    obtain ⟨hxy,hu⟩ := opairM_inj h
    rw [recover_img hxy (fun x hx y hy => inj x (s _ hx) y (t _ hy)),hu]
  have vi := fun x hx y hy => inj x (hp.2.1.2.2.1 x hx) y (hq.2.1.2.2.1 y hy)
  refine hp.normal.trans (Eq.trans (pack_eq.mpr ⟨recover_img hn nodes,?_,recover_img hvert vi,
    recover_img hsd (fun x hx y hy => nodes x (hp.2.1.2.2.2.1 x hx) y (hq.2.1.2.2.2.1 y hy)),
    recover_img hedge ?_⟩) hq.normal.symm)
  · obtain ⟨X,r,_,hx⟩ := hp.top_mem
    obtain ⟨Y,u,_,hy⟩ := hq.top_mem
    rw [hx,hy,fstM_opairM,fstM_opairM] at top
    rw [hx,hy,sndM_opairM,sndM_opairM] at hr
    rw [hx,hy,top,hr]
  · intro a h1 b h2 h
    obtain ⟨i,j,c,hi,hj,_,rfl⟩ := hp.edge_mem h1
    obtain ⟨x,y,u,hx,hy,_,rfl⟩ := hq.edge_mem h2
    simp only [normEdge,fstM_opairM,sndM_opairM] at h
    obtain ⟨hij,hu⟩ := opairM_inj h
    obtain ⟨hix,hjy⟩ := opairM_inj hij
    rw [vi _ hi _ hx hix,vi _ hj _ hy hjy,hu]
#print axioms shape_eq
end E949.Prep.Code
