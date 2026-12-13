import PrepShapeMap
import PrepMorassParts
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ p q e d : M}
local notation "T(" p ")" => fstM (topCode p)

variable {g : M → M}

theorem Match.vert (m : Match p q e d g) (hp : Valid κ p) (hq : Valid κ q)
    (hd : IsInjM d T(q) (omegaM M)) (hs : shape p e = shape q d)
    (x : M) (hx : vertex p x) : vertex q (g x) := by
  have hv := (opairM_inj (opairM_inj (opairM_inj (opairM_inj hs).1).1).2).2
  have mem : (e ⬝ₘ x) ∈ₘ normImg defFn2_appM e (vertCode p) := normMem.mpr ⟨x,hx,rfl⟩
  rw [hv] at mem
  obtain ⟨y,hy,eq⟩ := normMem.mp mem
  have h := m.onto x (hp.2.1.2.2.1 _ hx)
  rw [hd.2 _ h.1 _ (hq.2.1.2.2.1 _ hy) (h.2.trans eq.symm)]
  exact hy

theorem Match.col (m : Match p q e d g) (hp : Valid κ p) (hq : Valid κ q)
    (hd : IsInjM d T(q) (omegaM M)) (hs : shape p e = shape q d)
    {i j : M} (hi : vertex p i) (hj : vertex p j) {c : Level M}
    (hc : coloured p i j c) : coloured q (g i) (g j) c := by
  have hedge := (opairM_inj (opairM_inj hs).1).2
  have mem : normEdge e (opairM (opairM i j) c.val) ∈ₘ normImg defNormEdge e (edgeCode p) :=
    normMem.mpr ⟨_,hc,rfl⟩
  rw [hedge] at mem
  obtain ⟨z,hz,eq⟩ := normMem.mp mem
  obtain ⟨a,b,t,ha,hb,_,rfl⟩ := hq.edge_mem hz
  simp only [normEdge,fstM_opairM,sndM_opairM] at eq
  obtain ⟨he,ht⟩ := opairM_inj eq
  obtain ⟨ea,eb⟩ := opairM_inj he
  have mi := m.onto i (hp.2.1.2.2.1 _ hi)
  have mj := m.onto j (hp.2.1.2.2.1 _ hj)
  rw [hd.2 _ mi.1 _ (hq.2.1.2.2.1 _ ha) (mi.2.trans ea.symm),
      hd.2 _ mj.1 _ (hq.2.1.2.2.1 _ hb) (mj.2.trans eb.symm), ← (show t = c from Subtype.ext ht)]
  exact hz

theorem Match.twin (m : Match p q e d g) (hp : Valid κ p) (hq : Valid κ q)
    (he : IsInjM e T(p) (omegaM M)) (hd : IsInjM d T(q) (omegaM M))
    (hs : shape p e = shape q d) {a b : Approx M (Level M)}
    (pa : Represents κ p a) (qb : Represents κ q b) : Approx.Twin a b g := by
  have vertexMap : ∀ i ∈ a.mat.verts, g i ∈ b.mat.verts := fun i hi =>
    (qb.vertex_iff _).mp (m.vert hp hq hd hs i ((pa.vertex_iff _).mpr hi))
  refine ⟨?_,?_,vertexMap,?_⟩
  · rintro ⟨X,r⟩ hx
    rw [← pa.nodesEq] at hx
    obtain ⟨Y,hy,hyr⟩ := hx
    change points Y = X at hy
    subst X
    have nodesEq := (opairM_inj (opairM_inj (opairM_inj (opairM_inj hs).1).1).1).1
    have mem : normNode e (opairM Y r.val) ∈ₘ normImg defNormNode e (nodeCode p) :=
      normMem.mpr ⟨_,hyr,rfl⟩
    rw [nodesEq] at mem
    obtain ⟨Z,hz,eq⟩ := m.node hp hq hd hyr mem
    change (g '' points Y,r) ∈ b.nodes
    rw [eq]
    exact (qb.node_iff _ _).mp hz
  · intro x hx
    exact m.fix x (show x ∈ points T(p) by rw [pa.coords]; exact hx.1)
      (show x ∈ points T(q) by rw [qb.coords]; exact hx.2)
  · intro i hi j hj ne
    have vi := (pa.vertex_iff i).mpr hi
    have vj := (pa.vertex_iff j).mpr hj
    have ti := hp.2.1.2.2.1 _ vi
    have tj := hp.2.1.2.2.1 _ vj
    have gn : g i ≠ g j := fun h => ne (he.2 i ti j tj
      ((m.onto i ti).2.symm.trans ((congrArg (fun x => d ⬝ₘ x) h).trans (m.onto j tj).2)))
    exact (qb.edgeEq _ (vertexMap _ hi) _ (vertexMap _ hj) gn _).mp
      (m.col hp hq hd hs vi vj ((pa.edgeEq i hi j hj ne _).mpr rfl))
#print axioms Match.twin
end E949.Prep.Code
