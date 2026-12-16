import Q484.CrystalFull.ManyCharts

namespace Q484.CrystalFull
open MvPolynomial Q484.JointCrystal
noncomputable section

variable {σ F K : Type} [Field F] [Field K] [Algebra F K]

def manyDet (F : Type) [Field F] (s : σ) : MvPolynomial (Slots σ) F :=
  X (s,0,0)*X (s,1,1)-X (s,0,1)*X (s,1,0)-1

private def kills {R : Type} [CommRing R] (x : R) : Ideal R where
  carrier := {d | d*x = 0}
  zero_mem' := zero_mul _
  add_mem' := by
    intro a b ha hb
    change a*x = 0 at ha
    change b*x = 0 at hb
    change (a+b)*x = 0
    rw [add_mul,ha,hb,add_zero]
  smul_mem' := by
    intro a b hb
    change b*x = 0 at hb
    change a*b*x = 0
    rw [mul_assoc,hb,mul_zero]

/-- At a maximal ideal above the annihilator, choose the first-row pivot
of each comparison matrix independently in the residue field. -/
theorem many_kernel [Infinite K] {B : σ → Frame K}
    (hB : ∀ i, (B i).det = 1)
    (hi : AlgebraicIndependent F (chart (fun _ => true) B))
    (p : MvPolynomial (Slots σ) F) :
    aeval (entries B) p = 0 ↔ p ∈ Ideal.span (Set.range (manyDet (σ := σ) F)) := by
  classical
  let I := Ideal.span (Set.range (manyDet (σ := σ) F))
  let R := MvPolynomial (Slots σ) F ⧸ I
  let f : MvPolynomial (Slots σ) F →ₐ[F] R := Ideal.Quotient.mkₐ F I
  let T : σ → Frame R := fun s => Matrix.of fun i j => f (X (s,i,j))
  have ht (s : σ) : (T s).det = 1 := by
    have h : f (manyDet F s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self s))
    simp only [manyDet,map_mul,map_sub,map_one] at h
    rw [Matrix.det_fin_two]
    exact sub_eq_zero.mp h
  have ef : (aeval (entries T) : MvPolynomial (Slots σ) F →ₐ[F] R) = f := by
    ext i
    rw [aeval_X]
    rfl
  constructor
  · intro hp
    suffices h : f p = 0 from Ideal.Quotient.eq_zero_iff_mem.mp h
    by_contra hn
    have proper : kills (f p) ≠ ⊤ := by
      intro h
      have h1 : (1 : R) ∈ kills (f p) := by rw [h]; exact Submodule.mem_top
      change 1 * f p = 0 at h1
      exact hn (by simpa using h1)
    obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ proper
    letI : m.IsMaximal := hm
    letI : Field (R ⧸ m) := Ideal.Quotient.field m
    let g : R →ₐ[F] R ⧸ m := Ideal.Quotient.mkₐ F m
    let b : σ → Bool := fun s => decide (g (T s 0 0) ≠ 0)
    have pivot (s : σ) : g (chart b T (s,0)) ≠ 0 := by
      by_cases h : g (T s 0 0) = 0
      · have e := ht s
        rw [Matrix.det_fin_two] at e
        have he := congrArg g e
        rw [map_sub,map_mul,map_mul,map_one,h,zero_mul] at he
        have hb : g (T s 0 1) ≠ 0 := by
          intro hz
          rw [hz,zero_mul,sub_zero] at he
          exact zero_ne_one he
        simpa [chart,entries,chartIndex,b,h] using hb
      · simpa [chart,entries,chartIndex,b,h] using h
    obtain ⟨q,d,hq,hd⟩ := clearCharts b p
    have hq0 : q = 0 := algebraicIndependent_iff.mp (many_charts hB hi b) q (by
      rw [hq K B hB,hp,zero_mul])
    have he := hq R T ht
    rw [hq0,map_zero,ef] at he
    have hmem : aeval (chart b T) d ∈ m :=
      hle (show aeval (chart b T) d ∈ kills (f p) from (mul_comm _ _).trans he.symm)
    have hg : g (aeval (chart b T) d) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    have ec : g.comp (aeval (chart b T)) = aeval (g ∘ chart b T) := by
      ext i
      simp
    exact hd (R ⧸ m) (g ∘ chart b T) pivot ((DFunLike.congr_fun ec d).symm.trans hg)
  · intro hp
    have incl : I ≤ RingHom.ker (aeval (entries B) : MvPolynomial (Slots σ) F →ₐ[F] K) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨s,rfl⟩
      change aeval (entries B) (manyDet F s) = 0
      have h := hB s
      rw [Matrix.det_fin_two] at h
      simp [manyDet,entries,h]
    exact incl hp

theorem many_standard {B : σ → Frame K}
    (hi : AlgebraicIndependent F (freeEntries (Empty.elim : Empty → K) B)) :
    AlgebraicIndependent F (chart (fun _ => true) B) := by
  have h : chart (fun _ => true) B =
      freeEntries (Empty.elim : Empty → K) B ∘ Sum.inr := by
    funext ⟨s,j⟩
    fin_cases j <;> rfl
  rw [h]
  exact hi.comp _ (fun _ _ h => Sum.inr.inj h)

end
end Q484.CrystalFull

