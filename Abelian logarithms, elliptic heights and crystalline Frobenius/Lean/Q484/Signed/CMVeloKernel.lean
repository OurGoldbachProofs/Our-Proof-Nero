import Q484.Signed.SigmaPointDisc

namespace Q484.Signed
open WeierstrassCurve.Affine

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K}

def veloCubic (W : WeierstrassCurve.Affine K) (x : K) :=
  x^3 + W.a₂*x^2 + W.a₄*x + W.a₆

def veloSlope (W : WeierstrassCurve.Affine K) (x : K) :=
  3*x^2 + 2*W.a₂*x + W.a₄

theorem sigma_velo_expand (W : WeierstrassCurve.Affine K) (x t : K) (h : x ≠ t) :
    x - (2*veloSlope W x*(x-t)-4*veloCubic W x)/(2*(x-t)^2) =
      t + (veloSlope W t/(x-t) + 2*veloCubic W t/(x-t)^2) := by
  have hn := sub_ne_zero.mpr h
  unfold veloSlope veloCubic
  field_simp
  ring

private theorem velo_fibre_iff (P Q : W.Point) (hp : P ≠ 0) (hq : Q ≠ 0) :
    sigmaPointX P = sigmaPointX Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some u v k => exact Point.X_eq_iff

private theorem velo_two (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (P : W.Point) (hp : P ≠ 0) :
    (P = -P ↔ veloCubic W (sigmaPointX P) = 0) ∧
    (P = -P → veloSlope W (sigmaPointX P) ≠ 0) := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    have eq : y^2 = veloCubic W x := by
      simpa only [h1,h3,zero_mul,add_zero,veloCubic] using (equation_iff ..).mp h.1
    simp only [Point.neg_some,Point.some.injEq,true_and,sigmaPointX,negY,h1,h3,zero_mul,sub_zero]
    constructor
    · rw [← eq]
      constructor
      · intro e
        have hy : y = 0 := by linear_combination e / 2
        simp [hy]
      · intro e
        rw [show y = 0 from by by_contra hy; exact pow_ne_zero 2 hy e,neg_zero]
    · intro e
      have ns := ((nonsingular_iff ..).mp h).2
      simp only [h1,h3,zero_mul,sub_zero] at ns
      exact Ne.symm (ns.resolve_right (not_not.mpr e))

variable (H : AddSubgroup W.Point) [Fintype H]

noncomputable def veloXs : Finset K :=
  (Finset.univ.erase (0 : H)).image (fun P : H => sigmaPointX (P : W.Point))

noncomputable def veloMult (t : K) : ℕ :=
  ((Finset.univ.erase (0 : H)).filter (fun P : H => sigmaPointX (P : W.Point) = t)).card

theorem sigma_velo_multiplicity (h1 : W.a₁ = 0) (h3 : W.a₃ = 0) (t : K) (ht : t ∈ veloXs H) :
    (veloMult H t = 1 ∧ veloSlope W t ≠ 0 ∧ veloCubic W t = 0) ∨
    (veloMult H t = 2 ∧ veloCubic W t ≠ 0) := by
  obtain ⟨P,hp,rfl⟩ := Finset.mem_image.mp ht
  have np := (Finset.mem_erase.mp hp).1
  have np' : (P : W.Point) ≠ 0 := fun e => np (Subtype.ext e)
  have hf : ((Finset.univ.erase (0 : H)).filter (fun Q : H =>
      sigmaPointX (Q : W.Point) = sigmaPointX (P : W.Point))) = {P,-P} := by
    ext Q
    by_cases nq : Q = 0
    · subst Q
      simp [Ne.symm np, Ne.symm (neg_ne_zero.mpr np)]
    have nq' : (Q : W.Point) ≠ 0 := fun e => nq (Subtype.ext e)
    rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,velo_fibre_iff _ _ nq' np']
    constructor
    · rintro ⟨_,e | e⟩
      · exact Or.inl (Subtype.ext e)
      · exact Or.inr (Subtype.ext e)
    · intro hq
      refine ⟨Finset.mem_erase.mpr ⟨nq,Finset.mem_univ _⟩,?_⟩
      rcases hq with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  obtain ⟨he,hs⟩ := velo_two h1 h3 P.val np'
  unfold veloMult
  rw [hf]
  by_cases h : P = -P
  · have e : (P : W.Point) = -(P : W.Point) := congrArg Subtype.val h
    exact Or.inl ⟨by rw [Finset.insert_eq_of_mem (Finset.mem_singleton.mpr h),Finset.card_singleton],
      hs e, he.mp e⟩
  · exact Or.inr ⟨by simp [h], fun z => h (Subtype.ext (he.mpr z))⟩

end Q484.Signed


