import Q473Plus.Exact.Bracket

namespace Q473Plus.Elliptic
open Q473Plus.Exact

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

abbrev Triple (A : Type*) := A × A × A

def comm (x y : Triple K) : Triple K :=
  (x.2.1*y.2.2-x.2.2*y.2.1, 2*(x.1*y.2.1-x.2.1*y.1), 2*(x.2.2*y.1-x.1*y.2.2))

def volume (x y z : Triple K) : K :=
  x.1*(y.2.1*z.2.2-y.2.2*z.2.1) + y.1*(z.2.1*x.2.2-z.2.2*x.2.1) +
    z.1*(x.2.1*y.2.2-x.2.2*y.2.1)

theorem cyclic (x y z : Triple K) : volume y z x = volume x y z := by
  unfold volume
  ring

theorem double (x y z : Triple K) :
    comm (comm z x) (comm x y) = (-4 * volume x y z) • x := by
  ext <;> simp [comm, volume] <;> ring

variable (R)
def bracket : Triple K →ₗ[R] Triple K →ₗ[R] Triple K :=
  LinearMap.mk₂ R comm
    (by intros; ext <;> simp [comm] <;> ring)
    (by intros; ext <;> simp [comm, Algebra.smul_def] <;> ring)
    (by intros; ext <;> simp [comm] <;> ring)
    (by intros; ext <;> simp [comm, Algebra.smul_def] <;> ring)

def lattice (x y z : Triple K) := Submodule.span R ({x,y,z} : Set (Triple K))

theorem first (x y z : Triple K) :
    bracketSpan (bracket R) (lattice R x y z) =
      lattice R (comm y z) (comm z x) (comm x y) := by
  have alt (u : Triple K) : comm u u = 0 := by ext <;> simp [comm] <;> ring
  have flip (u v : Triple K) : comm u v = -comm v u := by ext <;> simp [comm] <;> ring
  unfold lattice
  apply le_antisymm
  · apply bracketSpan_le
    intro u hu v hv
    change comm u v ∈ _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with hu|hu|hu <;> rcases hv with hv|hv|hv <;> rw [hu,hv]
    · rw [alt]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (by simp)
    · rw [flip x z]; apply Submodule.neg_mem; exact Submodule.subset_span (by simp)
    · rw [flip y x]; apply Submodule.neg_mem; exact Submodule.subset_span (by simp)
    · rw [alt]; exact Submodule.zero_mem _
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
    · rw [flip z y]; apply Submodule.neg_mem; exact Submodule.subset_span (by simp)
    · rw [alt]; exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    intro u hu
    have h (a b : Triple K) (ha : a ∈ ({x,y,z} : Set _)) (hb : b ∈ ({x,y,z} : Set _)) :
        comm a b ∈ bracketSpan (bracket R) (lattice R x y z) :=
      Submodule.subset_span ⟨a,Submodule.subset_span ha,b,Submodule.subset_span hb,rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl <;> apply h <;> simp

def scale (c : K) : Triple K →ₗ[R] Triple K :=
  { toFun := fun x => c • x
    map_add' := smul_add c
    map_smul' := fun a x => smul_comm c a x }

theorem homothety (x y z : Triple K) :
    bracketSpan (bracket R) (bracketSpan (bracket R) (lattice R x y z)) =
      (lattice R x y z).map (scale R (-4 * volume x y z)) := by
  rw [first, first, double x y z, double y z x, double z x y, cyclic x y z,
    cyclic y z x, cyclic x y z]
  unfold lattice
  rw [Submodule.map_span]
  simp only [Set.image_insert_eq, Set.image_singleton]
  rfl

end Q473Plus.Elliptic

