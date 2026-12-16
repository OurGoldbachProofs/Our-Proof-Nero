import Q484.CrystalFull.ManyOrbit
namespace Q484.CrystalFull
open MvPolynomial Q484.JointCrystal
noncomputable section
variable {σ F K : Type} [Field F] [Field K] [Algebra F K]

abbrev Slots (σ : Type) := σ × (Fin 2 × Fin 2)
def entries {R : Type} (T : σ → Frame R) (i : Slots σ) := T i.1 i.2.1 i.2.2

def chartIndex (b : σ → Bool) (i : σ × Fin 3) : Slots σ :=
  (i.1, (if b i.1 then ![(0,0),(0,1),(1,0)] else ![(0,1),(0,0),(1,1)]) i.2)

def chart {R : Type} (b : σ → Bool) (T : σ → Frame R) :=
  entries T ∘ chartIndex b

theorem clearCharts (b : σ → Bool) (p : MvPolynomial (Slots σ) F) :
    ∃ q d : MvPolynomial (σ × Fin 3) F,
      (∀ (R : Type) [CommRing R] [Algebra F R] (T : σ → Frame R),
        (∀ i, (T i).det = 1) →
        aeval (chart b T) q = aeval (entries T) p * aeval (chart b T) d) ∧
      ∀ (R : Type) [Field R] [Algebra F R] (x : σ × Fin 3 → R),
        (∀ i, x (i,0) ≠ 0) → aeval x d ≠ 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨C r, 1, by intros; simp, by intros; simp⟩
  | add p r hp hr =>
    obtain ⟨q,d,hq,hd⟩ := hp
    obtain ⟨s,e,hs,he⟩ := hr
    refine ⟨q*e+s*d,d*e,fun R _ _ T ht => ?_,fun R _ _ x hx => ?_⟩
    · simp only [map_add,map_mul,hq R T ht,hs R T ht]
      ring
    · rw [map_mul]
      exact mul_ne_zero (hd R x hx) (he R x hx)
  | mul_X p i hp =>
    obtain ⟨q,d,hq,hd⟩ := hp
    rcases i with ⟨s,i,j⟩
    let a : MvPolynomial (σ × Fin 3) F := X (s,0)
    let c : MvPolynomial (σ × Fin 3) F := X (s,1)
    let e : MvPolynomial (σ × Fin 3) F := X (s,2)
    let u := (if b s then !![a*a,c*a;e*a,1+c*e] else !![c*a,a*a;c*e-1,e*a]) i j
    refine ⟨q*u,d*a,fun R _ _ T ht => ?_,fun R _ _ x hx => ?_⟩
    · have aux : aeval (chart b T) u = T s i j * aeval (chart b T) a := by
        have h := ht s
        rw [Matrix.det_fin_two] at h
        cases hb : b s <;> fin_cases i <;> fin_cases j <;>
          simp [u,a,c,e,chart,chartIndex,entries,hb] <;>
          first | linear_combination h | linear_combination -h
      rw [map_mul,hq R T ht,aux,map_mul,map_mul]
      simp only [a,aeval_X]
      unfold entries
      ring
    · rw [map_mul]
      exact mul_ne_zero (hd R x hx) (by simpa [a] using hx s)

theorem many_charts {B : σ → Frame K} (hB : ∀ i, (B i).det = 1)
    (hi : AlgebraicIndependent F (chart (fun _ => true) B))
    [Infinite K] (b : σ → Bool) : AlgebraicIndependent F (chart b B) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  obtain ⟨q,d,hq,hd⟩ := clearCharts (fun _ : σ => true) (rename (chartIndex b) p)
  have hz : q = 0 := algebraicIndependent_iff.mp hi q (by
    rw [hq K B hB,aeval_rename]
    change aeval (chart b B) p * _ = 0
    rw [hp,zero_mul])
  apply MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective
  rw [map_zero]
  let S : σ × Fin 3 → Set K := fun _ => {a | a ≠ 0}
  apply MvPolynomial.funext_set S (fun _ => (Set.finite_singleton (0 : K)).infinite_compl)
  intro x hx
  let T : σ → Frame K := fun i => if b i then
    !![x (i,0),x (i,1);x (i,2),(1+x (i,1)*x (i,2))/x (i,0)]
    else !![x (i,1),x (i,0);(x (i,1)*x (i,2)-1)/x (i,0),x (i,2)]
  have ht (i : σ) : (T i).det = 1 := by
    have ha : x (i,0) ≠ 0 := hx _ (Set.mem_univ _)
    cases hb : b i <;> simp [T,hb,Matrix.det_fin_two,mul_div_cancel₀ _ ha]
  have he : chart b T = x := by
    funext ⟨i,j⟩
    cases hb : b i <;> fin_cases j <;> simp [chart,chartIndex,entries,T,hb]
  have hn : ∀ i, chart (fun _ => true) T (i,0) ≠ 0 := by
    intro i
    change T i 0 0 ≠ 0
    cases hb : b i
    · simpa [T,hb] using (show x (i,1) ≠ 0 from hx _ (Set.mem_univ _))
    · simpa [T,hb] using (show x (i,0) ≠ 0 from hx _ (Set.mem_univ _))
  have h := hq K T ht
  rw [hz,map_zero,aeval_rename] at h
  rw [map_zero,eval_map]
  change aeval x p = 0
  rw [← he]
  exact (mul_eq_zero.mp h.symm).resolve_right (hd K _ hn)

end
end Q484.CrystalFull


