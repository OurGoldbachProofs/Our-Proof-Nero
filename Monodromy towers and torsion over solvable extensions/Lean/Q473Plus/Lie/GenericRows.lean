import Q473Plus.Lie.ColumnEval
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple

theorem generic_rows {K σ : Type} [Field K] {r : ℕ}
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (ev : MvPolynomial σ ℤ →+* K)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (hb : ∀ v w k, B v w k = ∑ i, ∑ j, ev (poly id (b k i j)) * v i * w j)
    (φ : (Fin r → K) →ₗ[K] K) (hf : ∀ v, φ v = ∑ i, ev (poly id (f i)) * v i)
    (detect : ¬ Submodule.span K (triples B) ≤ LinearMap.ker φ)
    (whitehead : ∀ x, Triple.residual B x = 0 →
      LinearMap.range (linearD B x) = LinearMap.ker (linearE B x)) :
    ∃ x P Q u, (bracketTensor b f).equations ev 1 (· = 0) x P Q u := by
  obtain ⟨z,D,E,u,v,w,hr,hs,hd⟩ := split_detected B φ detect whitehead
  let x := pack3 z
  have hx : unpack3 x = z := (tripleEquiv K r).apply_symm_apply z
  let P := fun i j => pack3 (D (unpack3 (Pi.single j 1))) i
  let L := (tripleEquiv K r).symm.toLinearMap.comp E
  let Q := LinearMap.toMatrix' L
  have hQ (a : Fin r → K) : Q.mulVec a = pack3 (E a) := by
    exact LinearMap.toMatrix'_mulVec L a
  rw [← hx] at hr hs hd
  refine ⟨x,P,Q,![u,v,w],?_,?_,?_⟩
  · intro i
    obtain ⟨t,k,rfl⟩ := pos3_surjective i
    rw [residual_row]
    have hh := congrFun (congrArg pack3 hr) (pos3 t k)
    fin_cases t <;> simpa [pack3,unpack3,Triple.residual,Triple.quad,hb,mate,weight,
      show (1:Fin 3)+1 = 2 by decide,show (1:Fin 3)+2 = 0 by decide,
      show (2:Fin 3)+1 = 0 by decide,show (2:Fin 3)+2 = 1 by decide] using hh
  · intro i j
    obtain ⟨t,k,rfl⟩ := pos3_surjective i
    obtain ⟨a,l,rfl⟩ := pos3_surjective j
    rw [matrix_row b f ev x P Q t a k l,sub_eq_zero]
    let y : Fin (3*r) → K := Pi.single (pos3 a l) 1
    have col : unpack3 (fun i => P i (pos3 a l)) = D (unpack3 y) :=
      (tripleEquiv K r).apply_symm_apply _
    have hh := congrArg (tripleEquiv K r).symm (hs (unpack3 y))
    rw [map_add] at hh
    change pack3 (differential B (unpack3 x) (D (unpack3 y))) +
      pack3 (E (boundary B (unpack3 x) (unpack3 y))) = pack3 (unpack3 y) at hh
    rw [← col,← hQ,show pack3 (unpack3 y) = y from (tripleEquiv K r).symm_apply_apply y] at hh
    have he := congrFun hh (pos3 t k)
    rw [Pi.add_apply,differential_entry b ev B hb] at he
    simpa only [y,Matrix.mulVec,dotProduct,boundary_entry b ev B hb,Pi.single_apply,one_pow] using he
  · have hφ (t : Fin 3) : (∑ i, ev (poly id (f i)) * x (pos3 t i)) = φ (fun i => x (pos3 t i)) := (hf _).symm
    simp only [sub_eq_zero,one_pow]
    simp only [← Finset.sum_mul,detection_row,hφ]
    simpa [Fin.sum_univ_succ,unpack3,add_assoc] using hd

end Q473Plus.Lie.Grid

