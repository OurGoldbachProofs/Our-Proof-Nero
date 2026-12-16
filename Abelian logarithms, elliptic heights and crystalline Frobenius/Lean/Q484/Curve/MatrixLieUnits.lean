import Mathlib
namespace Q484.Curve
open Module
open scoped Classical Matrix
noncomputable section
variable {F σ V : Type*} [Field F] [Fintype σ] {n : ℕ}
    [AddCommGroup V] [Module F V]

def lieUnit (s : σ) (i j : Fin n) : σ → Matrix (Fin n) (Fin n) F :=
  fun t => Matrix.of fun u v => if t = s ∧ u = i ∧ v = j then 1 else 0

theorem lieUnit_mul (s t : σ) (i j k l : Fin n) :
    (lieUnit s i j : σ → Matrix (Fin n) (Fin n) F) * lieUnit t k l =
      if s = t ∧ j = k then lieUnit s i l else 0 := by
  funext r
  ext u v
  by_cases h : s = t
  · subst t
    by_cases hj : j = k
    · subst k
      simp [lieUnit, Matrix.mul_apply, ite_and] <;> split_ifs <;> rfl
    · simp [lieUnit, Matrix.mul_apply, ite_and,hj,Ne.symm hj]
  · by_cases hr : r = s
    · subst r
      simp [lieUnit, Matrix.mul_apply,h]
    · simp [lieUnit, Matrix.mul_apply,h,hr]

theorem lieUnit_sum :
    (∑ s : σ, ∑ i : Fin n, (lieUnit s i i : σ → Matrix (Fin n) (Fin n) F)) = 1 := by
  funext r
  ext u v
  simp [Finset.sum_apply,Matrix.sum_apply,lieUnit,ite_and,Matrix.one_apply,eq_comm]

theorem lieUnit_row (s : σ) (i j : Fin n) (A : σ → Matrix (Fin n) (Fin n) F) :
    lieUnit s i j * A = ∑ k, A s j k • lieUnit s i k := by
  funext r
  ext u v
  by_cases hr : r = s
  · subst r
    simp [Matrix.mul_apply,lieUnit,Finset.sum_apply,Matrix.sum_apply,ite_and]
  · simp [Matrix.mul_apply,lieUnit,Finset.sum_apply,Matrix.sum_apply,hr]

variable (φ : (σ → Matrix (Fin n) (Fin n) F) →ₐ[F] Module.End F V) (o : Fin n)

abbrev lieCorner (s : σ) := LinearMap.range (φ (lieUnit s o o))

def liePart (s : σ) (i : Fin n) : V →ₗ[F] lieCorner φ o s :=
  (φ (lieUnit s o i)).codRestrict _ fun x => by
    refine ⟨φ (lieUnit s o i) x, ?_⟩
    rw [← Module.End.mul_apply,← map_mul,lieUnit_mul,if_pos ⟨rfl,rfl⟩]

def lieParts : V →ₗ[F] (∀ s : σ, Fin n → lieCorner φ o s) :=
  LinearMap.pi fun s => LinearMap.pi fun i => liePart φ o s i

theorem lieParts_bijective : Function.Bijective (lieParts φ o) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h (s : σ) (i : Fin n) : φ (lieUnit s o i) x = 0 :=
      congrArg Subtype.val (congrFun (congrFun hx s) i)
    have he (s : σ) (i : Fin n) : φ (lieUnit s i i) x = 0 := by
      have hh := congrArg (φ (lieUnit s i o)) (h s i)
      rwa [map_zero,← Module.End.mul_apply,← map_mul,lieUnit_mul,if_pos ⟨rfl,rfl⟩] at hh
    have hu := congrArg (fun A => φ A x) (lieUnit_sum (σ := σ) (F := F) (n := n))
    simpa [map_sum,LinearMap.sum_apply,he] using hu.symm
  · intro y
    refine ⟨∑ t, ∑ k, φ (lieUnit t k o) (y t k).val, ?_⟩
    funext s i
    apply Subtype.ext
    change φ (lieUnit s o i) _ = (y s i).val
    simp only [map_sum,← Module.End.mul_apply,← map_mul,lieUnit_mul]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single i]
      · rw [if_pos ⟨rfl,rfl⟩]
        obtain ⟨w,hw⟩ := (y s i).property
        rw [← hw,← Module.End.mul_apply,← map_mul,lieUnit_mul,if_pos ⟨rfl,rfl⟩]
      · intro k _ hk; simp [Ne.symm hk]
      · simp
    · intro t _ ht; apply Finset.sum_eq_zero; intro k _; simp [Ne.symm ht]
    · simp


end
end Q484.Curve




