import EncFrame
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Restriction E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

def liftFamily {g : M → M → M} (hg : DefFn2 M g) (p S : M) :=
  imageM S (DefFn2.fix_left hg p)

theorem liftFamily_def {g : M → M → M} (hg : DefFn2 M g) : DefFn2 M (liftFamily hg) := by
  have h5 : Definable M (fun t : Fin 5 → M => t 4 ∈ₘ t 1 ∧ g (t 0) (t 4) = t 3) :=
    (Definable.mem 4 1).and (Definable.reindex (g := (![0,4,3] : Fin 3 → Fin 5)) hg)
  have h4 : Definable M (fun t : Fin 4 → M =>
      t 3 ∈ₘ t 2 ↔ ∃ x, x ∈ₘ t 1 ∧ g (t 0) x = t 3) :=
    (Definable.mem 3 2).iff ((Definable.ex h5).iff_of_equiv fun _ => Iff.rfl)
  exact (Definable.all h4).iff_of_equiv fun t => by
    change (∀ y : M, y ∈ₘ t 2 ↔ ∃ x, x ∈ₘ t 1 ∧ g (t 0) x = y) ↔ liftFamily hg (t 0) (t 1) = t 2
    constructor
    · intro h
      exact extM fun y => (mem_imageM (DefFn2.fix_left hg _)).trans (h y).symm
    · intro h
      rw [← h]
      intro y
      exact mem_imageM _

def moveEntry (f t : M) := opairM (f ⬝ₘ fstM t) (sndM t)
theorem moveEntry_def : DefFn2 M (moveEntry (M := M)) := by
  apply fn₂
  exact (defFn1_fstM.comp2 (defFn1_sndM.comp defFn1_fstM) defFn2_appM).comp2
    (defFn1_sndM.comp defFn1_sndM) defFn2_opairM

def moveVector (f v : M) := liftFamily moveEntry_def f v
theorem moveVector_def : DefFn2 M (moveVector (M := M)) := liftFamily_def moveEntry_def

def moveSpec (f S : M) := liftFamily moveVector_def f S
theorem moveSpec_def : DefFn2 M (moveSpec (M := M)) := liftFamily_def moveVector_def

theorem moveVector_graph {ι κ : Type} {idx : ι → M} {lab : κ → M} {rat : ℚ → M}
    {f v : M} {i : ι → κ} {send : (ι → ℚ) → κ → ℚ} {x : ι → ℚ}
    (r : Relabels i send) (law : ∀ k, (f ⬝ₘ idx k) = lab (i k))
    (hx : members v = Graph idx rat x) :
    members (moveVector f v) = Graph lab rat (send x) := by
  ext y
  change y ∈ₘ imageM v (DefFn2.fix_left moveEntry_def f) ↔ _
  rw [mem_imageM]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨j,hj,rfl⟩ := (Set.ext_iff.mp hx t).mp ht
    refine ⟨i j,by rw [r.1]; exact hj,?_⟩
    rw [moveEntry,fstM_opairM,sndM_opairM,law,r.1]
  · rintro ⟨j,hj,rfl⟩
    have hh : j ∈ Set.range i := by
      by_contra h
      exact hj (r.2 x j h)
    obtain ⟨k,rfl⟩ := hh
    rw [r.1] at hj
    refine ⟨_,(Set.ext_iff.mp hx _).mpr ⟨k,hj,rfl⟩,?_⟩
    rw [moveEntry,fstM_opairM,sndM_opairM,law,r.1]

theorem moveSpec_graph {ι κ : Type} [Fintype ι] {idx : ι → M} {lab : κ → M} {rat : ℚ → M}
    {f S : M} {i : ι → κ} {send : (ι → ℚ) → κ → ℚ} {T : Set (ι → ℚ)}
    (r : Relabels i send) (law : ∀ k, (f ⬝ₘ idx k) = lab (i k))
    (hs : ∀ v, v ∈ₘ S ↔ ∃ x ∈ T, members v = Graph idx rat x) (w : M) :
    w ∈ₘ moveSpec f S ↔ ∃ y ∈ send '' T, members w = Graph lab rat y := by
  unfold moveSpec liftFamily
  rw [mem_imageM]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨x,hx,h⟩ := (hs v).mp hv
    exact ⟨_,⟨x,hx,rfl⟩,moveVector_graph r law h⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,hw⟩
    obtain ⟨v,hv,_⟩ := graph_exists idx rat (x := x) (Set.toFinite _)
    exact ⟨v,(hs v).mpr ⟨x,hx,hv⟩,graph_unique lab rat (moveVector_graph r law hv) hw⟩

#print axioms moveSpec_graph
end
end E949.Enc
