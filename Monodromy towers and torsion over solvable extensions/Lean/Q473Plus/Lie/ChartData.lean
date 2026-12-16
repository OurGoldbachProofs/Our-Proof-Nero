import Q473Plus.Lie.FormChart
import Q473Plus.Lie.ChartRemainder
namespace Q473Plus.Lie.Greenberg
open Polynomial

theorem chart_data {A R K E ι τ : Type} {B : Type*} [CommRing A] [CommRing R] [IsDomain R]
    [DecidableEq A] [DecidableEq A[X]] [CommRing B] [Algebra A B] [CharZero R]
    (U : Submonoid A) [IsLocalization U B]
    (hu : ∀ a ∈ U, ∃ n : ℕ, 0 < n ∧ a = n)
    (F : Finset A) (h : A →+* R) (onto : Function.Surjective h)
    (ker : ∀ a, h a = 0 ↔ algebraMap A B a ∈ rational (algebraMap A B) F)
    [Field K] [Field E] [Algebra R K] [IsFractionRing R K]
    [Algebra K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
    [Fintype ι] [Fintype τ] (a : τ → Option ι → Option ι → A) (y : ι → E)
    (hy : ∀ t, form (a t) ((algebraMap K E).comp ((algebraMap R K).comp h)) 1 y = 0) :
    ∃ q : A, algebraMap A B q ∉ rational (algebraMap A B) F ∧
      ∃ M : A[X], M.Monic ∧ 0 < M.natDegree ∧
      ∃ w : ι → A[X], ∀ t, ∃ u : Expression A[X],
        u.value (liftedList F M) = form (a t) C (C q) w := by
  obtain ⟨M,hm,hd,q,hq,w,hw⟩ := form_chart (K := K) h onto a y hy
  obtain ⟨d,hpos,hv⟩ := clear_remainders U hu F h (fun x => (ker x).mp)
    M hm (fun t => form (a t) C (C q) w) hw
  refine ⟨(d : A)*q,?_,M,hm,hd,fun i => C (d : A)*w i,fun t => ?_⟩
  · rw [← ker,map_mul,map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') hq
  · rw [map_mul,form_scale]
    exact hv t

end Q473Plus.Lie.Greenberg
