import Q484.Signed.CMReceivingFrame

namespace Q484.Signed
open Q484.Crystal Q484.Height Q484.HeightGrid Q484.Readout MvPolynomial
noncomputable section
variable {I J K : Type} [Field K] [CharZero K]

def cmMarkField (x : MarkParam I J → K) := IntermediateField.adjoin ℚ (Set.range x)

def cmMarkLift (x : MarkParam I J → K) (i : MarkParam I J) : ↥(cmMarkField x) :=
  ⟨x i,IntermediateField.subset_adjoin ℚ (Set.range x) (Set.mem_range_self i)⟩

theorem cm_mark_aeval (x : MarkParam I J → K) (f : MvPolynomial (MarkIndex I J) ℚ) :
    aeval (projectMarks x) f = 0 ↔ aeval (projectMarks (cmMarkLift x)) f = 0 := by
  let φ : ↥(cmMarkField x) →ₐ[ℚ] K := (cmMarkField x).val
  have h : (aeval (projectMarks x) : MvPolynomial (MarkIndex I J) ℚ →ₐ[ℚ] K) =
      φ.comp (aeval (projectMarks (cmMarkLift x))) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  rw [h,AlgHom.comp_apply,map_eq_zero_iff φ φ.injective]

variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem cm_mark_obstruction (x : MarkParam I J → K) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (bad : ¬ HasMarkedGrids U (projectMarks x)) :
    ∃ (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (r : ℕ)
      (Φ : MarkPower I J r →L[ℂ] ℂ), f ≠ 0 ∧ aeval (fun i => (a i : ℂ)) f ≠ 0 ∧
      (∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z f) ∧
      aeval (projectMarks (cmMarkLift x)) f = 0 := by
  by_contra hn
  apply bad
  intro f hf he
  obtain ⟨a,ha⟩ := Q484.Main.integralAnchor (K := ℂ) f hf
  obtain ⟨r,c,hc⟩ := marked_coefficients U f
  exact (hn ⟨f,a,r,continuousRationalFunctional ℂ c,hf,ha,hc,
    (cm_mark_aeval x f).mp he⟩).elim

end
end Q484.Signed
