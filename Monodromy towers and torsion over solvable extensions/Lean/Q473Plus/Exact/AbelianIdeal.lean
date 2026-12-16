import Q473Plus.Exact.Engel
import Q473Plus.Exact.JointKernel

namespace Q473Plus.Exact
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem nilCommutator (x y : Module.End K V) (h : x*(x*y-y*x) = (x*y-y*x)*x) :
    IsNilpotent (x*y-y*x) := by
  let D : Module.End K (Module.End K V) :=
    { toFun := fun a => x*a-a*x
      map_add' := by intro a b; simp only [mul_add,add_mul]; abel
      map_smul' := by intro c a; simp [mul_smul_comm,smul_mul_assoc,smul_sub] }
  apply nilpotentDerivative D _ y (sub_eq_zero.mpr h)
  intro u v
  change x*(u*v)-(u*v)*x = (x*u-u*x)*v+u*(x*v-v*x)
  noncomm_ring

theorem abelianOnSimple (S I : Submodule K (Module.End K V))
    (sub : I ≤ S) (ideal : ∀ a ∈ I, ∀ b ∈ S, a*b-b*a ∈ I)
    (lie : ∀ a ∈ S, ∀ b ∈ S, a*b-b*a ∈ S)
    (comm : ∀ a ∈ I, ∀ b ∈ I, a*b = b*a)
    (W : Submodule K V) (ne : W ≠ ⊥) (inv : invariantSet S W)
    (simple : ∀ T ≤ W, T ≠ ⊥ → invariantSet S T → W ≤ T) :
    ∀ a ∈ I, ∀ b ∈ S, ∀ v ∈ W, (a*b-b*a) v = 0 := by
  let Z : Set (Module.End K V) := {z | ∃ a ∈ I, ∃ b ∈ S, a*b-b*a = z}
  have inc : Z ⊆ I := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ideal a ha b hb
  have nil : ∀ a ∈ Z, IsNilpotent a := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact nilCommutator a b (comm a ha _ (ideal a ha b hb))
  obtain ⟨x,hx,nx,zero⟩ := jointKernel Z W ne
    (fun a ha => inv a (sub (inc ha))) nil
    (fun a ha b hb => comm a (inc ha) b (inc hb))
  let T := W ⊓ ⨅ z : Z, LinearMap.ker z.val
  have iff (v : V) : v ∈ T ↔ v ∈ W ∧ ∀ z ∈ Z, z v = 0 := by
    simp only [T,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]
  have nonzero : T ≠ ⊥ := by
    intro eq
    have h := (iff x).mpr ⟨hx,zero⟩
    rw [eq] at h
    exact nx h
  have st : invariantSet S T := by
    intro c hc v hv
    obtain ⟨hw,hz⟩ := (iff v).mp hv
    refine (iff _).mpr ⟨inv c hc _ hw,?_⟩
    intro z he
    have h := hz _ (show z*c-c*z ∈ Z from ⟨z,inc he,c,hc,rfl⟩)
    rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,hz z he,map_zero,sub_zero] at h
    exact h
  intro a ha b hb v hv
  exact ((iff v).mp (simple T inf_le_left nonzero st hv)).2 _ ⟨a,ha,b,hb,rfl⟩

end Q473Plus.Exact
