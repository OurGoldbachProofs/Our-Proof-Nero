import Q484.JointCrystal.Conclusion

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial Filter
noncomputable section

variable {ι κ K F : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] [Field F] [CharZero F] [Algebra F K]
  [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

/-- The target of the nonpure projection has the same tensor degree as the source. -/
def PhysicalByDegree
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (s : Finset (Fin 5 → ℤ)) (a : MarkIndex ι κ ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    ∃ D : ℕ, ∃ᶠ m : ℕ in atTop, ∃ N ≤ m^D, ∃ b : Node ι κ N,
      (∀ i, (b i).val = a i) ∧
      ∃ (W : Submodule ℂ (FrameTensor ι κ (2 * degreeBound p)))
        (c : Node ι κ N → Cross ι κ ℂ) (c₀ d : Cross ι κ K),
      Nonempty (Orbit (FrameTensor ι κ (2 * degreeBound p)) s U W (fun _ : Node ι κ N =>
        Real.exp (-(6*(m:ℝ)+3+((m^4:ℕ):ℝ))))) ∧
      Nonempty (Arithmetic W (frameForm (coeff p))
        (physicalJet (2 * degreeBound p) U c (gridValue p) b) m
        (receivingJet p mp B c₀ d b =
          Q484.Readout.pureCoordinates (2 * degreeBound p) (jetDirection ι κ K)))

theorem physical_level_by_degree (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hb : B.det = 1) (hu : U.det ≠ 0)
    (cmp : PhysicalByDegree mp B U)
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (s : Finset (Fin 5 → ℤ)) (a : MarkIndex ι κ ⊕ Fin 5 → ℕ) (ha : anchorValue p a ≠ 0) :
    Nonempty (Level (FrameTensor ι κ (2 * degreeBound p)) mp B p s a) := by
  obtain ⟨D,hm⟩ := cmp p s a ha
  obtain ⟨m,⟨N,hN,b,he,W,c,c₀,d,⟨o⟩,⟨T⟩⟩,hval,hanc⟩ :=
    (hm.and_eventually ((values_eventually p D).and
      (anchor_eventually p a ha U hu))).exists
  obtain ⟨op,vec,lower,anchor⟩ := hanc N b he
  have hn := norm_pos_iff.mp ((Real.exp_pos _).trans_le anchor)
  refine ⟨⟨N,b,he,m,U,W,m,6*(m:ℝ)+3+((m^4:ℕ):ℝ),by positivity,le_rfl,op,vec,
    hval N hN,lower,anchor,o,?_⟩⟩
  intro hz
  rw [receiving_read p mp B hb]
  exact arithmeticTrace p mp B U c c₀ d b hb hn W m T hz

theorem integerTests_by_degree (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hB : B.det = 1) (huDet : U.det ≠ 0)
    (cmp : PhysicalByDegree mp B U) : integerTests mp B := by
  intro p n z hn
  obtain ⟨u,v,hu⟩ := naturalShearAnchor (K := ℂ) p
    ⟨fun i => (n i : ℂ), fun i => (z i : ℂ), hn⟩
  obtain ⟨s,hs⟩ := finiteOrbit ι κ (FrameTensor ι κ (2 * degreeBound p)) (2 * degreeBound p)
  obtain ⟨l⟩ := physical_level_by_degree mp B U hB huDet cmp p s (Sum.elim u v) hu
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

theorem comparison_consequences_by_degree [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (mp : MarkIndex ι κ → K)
    (B T : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (ht : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0)
    (cmp : PhysicalByDegree mp B U) :
    RingHom.ker (aeval (markedEntries mp B) :
      MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) F →ₐ[F] K).toRingHom =
      Ideal.span {detRelation (MarkIndex ι κ) F} ∧
    KatzOrbit F T ∧
    AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) mp := by
  have tests := integerTests_by_degree mp B U hb hu cmp
  refine ⟨?_,orbit_of_double_frame A mp B T hb ht hsep ?_,
    marked_over_frobenius_of_integer_tests A mp B T hb ht hsep tests⟩
  · ext p
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact kernel_principal hb tests p
  · intro p hp n z
    exact (kernel_iff hb tests p).mp hp n _ (fiveShears_det z)

end
end Q484.JointCrystal
