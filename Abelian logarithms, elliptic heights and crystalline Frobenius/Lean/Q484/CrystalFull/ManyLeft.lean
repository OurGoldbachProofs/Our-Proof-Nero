import Q484.CrystalFull.ManyAction
import Q484.Crystal.PureOrbit
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]

def leftFamily {R : Type} [CommRing R] (U : Option σ → Frame R) :
    Matrix (Letter σ) (Letter σ) R :=
  Matrix.of fun i j => if i.1 = j.1 ∧ i.2.2 = j.2.2 then U i.1 i.2.1 j.2.1 else 0

def leftAt {R : Type} [CommRing R] (s : σ) (A : Frame R) :
    Matrix (Letter σ) (Letter σ) R := leftFamily (oneFactor s A)

theorem left_degree (s : σ) (i j : Letter σ) :
    ∃ p : MvPolynomial (Fin 5) ℂ, p.totalDegree ≤ 5 ∧
      ∀ z, eval z p = leftAt s (fiveShears z) i j := by
  simp only [leftAt,leftFamily,Matrix.of_apply,oneFactor]
  by_cases he : i.1 = j.1 ∧ i.2.2 = j.2.2
  · simp only [if_pos he]
    by_cases hs : i.1 = some s
    · simp only [if_pos hs]
      exact fiveShears_degree ℂ _ _
    · refine ⟨C ((1 : Frame ℂ) i.2.1 j.2.1),by simp,?_⟩
      intro z
      simp [hs]
  · exact ⟨0,by simp,fun z => by simp [he]⟩

theorem left_entry (F : Frame ℂ) (A : σ → Frame ℂ) (s : σ) (B : Frame ℂ) :
    (leftAt s B).mulVec (pairEntry F A) =
      pairEntry F (Function.update A s (B * A s)) := by
  funext i
  have he (j : Letter σ) : leftAt s B i j =
      ∑ k : Fin 2, if j = (i.1,k,i.2.2) then oneFactor s B i.1 i.2.1 k else 0 := by
    rcases j with ⟨r,u,v⟩
    by_cases hr : i.1 = r
    · subst r
      by_cases hv : i.2.2 = v
      · subst v
        simp [leftAt,leftFamily]
      · simp [leftAt,leftFamily,hv,Ne.symm hv]
    · simp [leftAt,leftFamily,hr,Ne.symm hr]
  simp only [Matrix.mulVec,dotProduct,he,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rcases i with ⟨_|r,u,v⟩
  · simp [pairEntry,oneFactor,Matrix.one_apply]
  · by_cases hr : r = s
    · subst r
      simp [pairEntry,oneFactor,Matrix.mul_apply]
    · simp [pairEntry,oneFactor,hr,Matrix.one_apply,Function.update_of_ne]

theorem many_left_tests (σ : Type) [DecidableEq σ] [Fintype σ] (h : ℕ) :
    ∃ S : Finset (Fin 5 → ℤ), ∀ W : Submodule ℂ (Words σ h → ℂ),
      (∀ s : σ, ∀ z ∈ S, ∀ x ∈ W,
        tensorOp (2*h) (leftAt s (fiveShears (fun j => (z j : ℂ)))) x ∈ W) →
      ∀ s : σ, ∀ B : Frame ℂ, B.det = 1 →
        ∀ x ∈ W, tensorOp (2*h) (leftAt s B) x ∈ W := by
  obtain ⟨S,hS⟩ := finite_tensor_tests (Letter σ) (2*h)
  exact ⟨S,fun W ht s => hS W (leftAt s) (left_degree s) (ht s)⟩

end
end Q484.CrystalFull


