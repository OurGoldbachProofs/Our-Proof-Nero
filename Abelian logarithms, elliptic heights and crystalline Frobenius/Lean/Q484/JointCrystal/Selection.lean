import Q484.JointCrystal.Comparison
import Q484.JointCrystal.Bounds
import Q484.JointCrystal.Kernel

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
noncomputable section

variable {ι κ K H : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] [NormedAddCommGroup H] [NormedSpace ℂ H]

abbrev degreeBound {α : Type} (p : MvPolynomial α ℚ) := p.totalDegree + 1
abbrev coeff (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ) :=
  frameCoeff p (degreeBound p) (Nat.le_succ _)

/-- The anchor is chosen independently of the stopped index. The same grid
and degree serve for both approximations and the arithmetic trace. -/
structure Level (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (s : Finset (Fin 5 → ℤ)) (a : MarkIndex ι κ ⊕ Fin 5 → ℕ) where
  N : ℕ
  b : Node ι κ N
  fixed : ∀ i, (b i).val = a i
  m : ℕ
  U : Matrix (Fin 2) (Fin 2) ℂ
  W : Submodule ℂ (FrameTensor ι κ (2 * degreeBound p))
  t : ℝ
  e : ℝ
  ht : 0 ≤ t
  rate : 6*t+3+((m^4 : ℕ) : ℝ) ≤ e
  op : ‖frameForm (coeff p)‖ ≤ Real.exp t
  vec : ‖gridVector (2 * degreeBound p) U b‖ ≤ Real.exp t
  values : ∀ i : Node ι κ N, ‖gridValue p i‖ ≤ Real.exp t
  lower : Real.exp (-t) ≤ ‖U.det ^ degreeBound p * gridValue p b‖
  anchor : Real.exp (-t) ≤ ‖gridValue p b‖
  orbit : Orbit H s U W (fun _ : Node ι κ N => Real.exp (-e))
  trace : aeval (markedEntries mp B) p = 0 →
    TraceData (rationalFunctional K (coeff p) (pureCoordinates _ (rawFrame 1 B mp)))
    W (frameForm (coeff p)) (fun _ : Node ι κ N => 1) (gridValue p)
    (gridVector (2 * degreeBound p) U) b ((2:ℝ)^(m^4))⁻¹

def HasLevels (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (s : Finset (Fin 5 → ℤ)) (a : MarkIndex ι κ ⊕ Fin 5 → ℕ),
    aeval (markedEntries (fun i => (a (.inl i) : ℂ))
      (fiveShears (fun i => (a (.inr i) : ℂ)))) p ≠ 0 →
    Nonempty (Level H mp B p s a)

theorem integerTests_of_levels (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (hB : B.det = 1) (levels : HasLevels H mp B) : integerTests mp B := by
  intro p n z hn
  obtain ⟨u,v,hu⟩ := naturalShearAnchor (K := ℂ) p
    ⟨fun i => (n i : ℂ), fun i => (z i : ℂ), hn⟩
  obtain ⟨s,hs⟩ := finiteOrbit ι κ H (2 * degreeBound p)
  obtain ⟨l⟩ := levels p s (Sum.elim u v) hu
  let D := fun _ : Node ι κ l.N => Real.exp (-l.e)
  let Z := gridVector (ι := ι) (κ := κ) (N := l.N) (2 * degreeBound p) l.U
  let d := fun _ : Node ι κ l.N => (1 : ℂ)
  choose Y hY hD using hs l.U l.W D l.orbit
  have read : frameForm (coeff p) (Z l.b) = l.U.det ^ degreeBound p * gridValue p l.b :=
    Classical.choose_spec (frame_functional p (degreeBound p) (Nat.le_succ _))
      ℂ l.U _ (markAt l.b) (fiveShears_det (shearAt l.b))
  have he : 2*l.t+1 ≤ l.e := by
    have hm : (0:ℝ) ≤ ((l.m^4 : ℕ) : ℝ) := by positivity
    linarith only [l.ht,l.rate,hm]
  have bounds := frame_bounds_of_exp (frameForm (coeff p)) d (gridValue p) Z l.b D
    l.t l.e l.ht he l.op l.vec
    (fun _ => by simpa [d] using Real.one_le_exp l.ht) l.values
    (by rw [read]; exact l.lower) l.anchor (fun _ => (Real.exp_pos _).le) (fun _ => le_rfl)
  have hb := hyperplane_budget (frameForm (coeff p)) d (gridValue p) Z Y l.b D
    ((2:ℝ)^(l.m^4))⁻¹ hD bounds.1
    (fun i => (bounds.2 i).trans (frame_exp_precision l.t l.e l.m l.rate))
  intro hz
  exact frame_nonvanishing p (degreeBound p) (Nat.le_succ _) B mp hB l.U
    shearAt markAt l.b d _ l.W Y hY Z (fun _ => rfl) (gridValue p) (fun _ => rfl)
    (norm_pos_iff.mp ((Real.exp_pos _).trans_le l.anchor)) hb (l.trace hz).exclude hz

end
end Q484.JointCrystal
