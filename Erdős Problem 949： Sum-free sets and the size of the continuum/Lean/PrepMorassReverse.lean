import PrepMorassGood
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

def Bounded (κ n : M) : Prop := n ⊆ₘ (powersetM κ ×ₘ succCardM (omegaM M))

theorem Bounded.unpack {κ n : M} (bd : Bounded κ n) {a : M} (ha : a ∈ₘ n) :
    ∃ X : M, ∃ r : Level M, X ⊆ₘ κ ∧ a = opairM X r.val := by
  obtain ⟨X,hx,r,hr,e⟩ := mem_prodM.mp (bd _ ha)
  exact ⟨X,⟨r,hr⟩,mem_powersetM.mp hx,e⟩

theorem laws_of_good {κ n : M} (bd : Bounded κ n) (ok : Good (nodes n)) : laws n := by
  intro a ha
  obtain ⟨X,r,_,rfl⟩ := bd.unpack ha
  have hx := (mem_nodes n X r).mpr ha
  rw [sndM_opairM]
  refine ⟨ok.pos _ hx,?_⟩
  intro b hb
  obtain ⟨Y,s,_,rfl⟩ := bd.unpack hb
  have hy := (mem_nodes n Y s).mpr hb
  simp only [fstM_opairM,sndM_opairM]
  refine ⟨fun sub => ⟨ok.mono _ hx _ hy sub,fun ne => ok.strict _ hx _ hy ⟨sub,ne⟩⟩,?_⟩
  intro lt
  obtain ⟨z,⟨Z,eq,hz⟩,sub,m⟩ := ok.meet _ hx _ hy lt
  rw [← eq] at sub m
  refine ⟨opairM Z z.2.val,hz,?_⟩
  rw [fstM_opairM]
  exact ⟨sub.1,sub.2,fun i hi => m (mem_interM.mp hi)⟩

theorem side_exists {κ n : M} (bd : Bounded κ n) (S : Family M (Level M))
    (fin : S.Finite) (sub : S ⊆ nodes n) :
    ∃ s : M, IsFiniteM s ∧ s ⊆ₘ n ∧ nodes s = S := by
  classical
  have existsRep : ∀ z : S, ∃ X : M, points X = z.val.1 ∧ tagged n X z.val.2.val :=
    fun z => sub z.property
  choose X hx using existsRep
  letI := fin.fintype
  obtain ⟨s,fs,eq⟩ := finite_realize (Set.finite_range (fun z : S => opairM (X z) z.val.2.val))
  have hs : ∀ a, a ∈ₘ s ↔ ∃ z : S, opairM (X z) z.val.2.val = a := by
    intro a
    change a ∈ members s ↔ _
    rw [eq]; rfl
  refine ⟨s,fs,?_,?_⟩
  · intro a ha
    obtain ⟨z,rfl⟩ := (hs a).mp ha
    exact (hx z).2
  · ext z
    constructor
    · rintro ⟨Y,hy,m⟩
      obtain ⟨w,e⟩ := (hs _).mp m
      obtain ⟨ex,er⟩ := opairM_inj e
      have zz : w.val = z := Prod.ext ((hx w).1.symm.trans (ex.symm ▸ hy : points (X w) = z.1)) (Subtype.ext er)
      exact zz ▸ w.property
    · intro hz
      exact ⟨_,(hx ⟨z,hz⟩).1,(hs _).mpr ⟨⟨z,hz⟩,rfl⟩⟩
#print axioms laws_of_good
end E949.Prep.Code
