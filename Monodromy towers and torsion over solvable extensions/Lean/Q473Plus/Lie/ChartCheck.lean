import Q473Plus.Lie.ChartData
import Q473Plus.Lie.FiniteTuple
import Q473Plus.Lie.ApproxTree
namespace Q473Plus.Lie.Greenberg
open Polynomial

abbrev ChartCode (A ι τ : Type) [CommRing A] :=
  A[X] × (ι → A[X]) × (τ → Expression A[X])

variable {A ι τ : Type} [CommRing A] [DecidableEq A] [DecidableEq A[X]]
    [Fintype ι] [Fintype τ]

noncomputable def chartTest (a : τ → Option ι → Option ι → A)
    (F : Finset A) (q : A) (D : ChartCode A ι τ) : Bool :=
  decide (D.1.leadingCoeff = 1 ∧ 0 < D.1.natDegree ∧
    ∀ t, (D.2.2 t).value (liftedList F D.1) = form (a t) C (C q) D.2.1)

theorem chartTest_iff (a : τ → Option ι → Option ι → A)
    (F : Finset A) (q : A) (D : ChartCode A ι τ) :
    chartTest a F q D = true ↔ D.1.leadingCoeff = 1 ∧ 0 < D.1.natDegree ∧
      ∀ t, (D.2.2 t).value (liftedList F D.1) = form (a t) C (C q) D.2.1 := by
  rw [chartTest,decide_eq_true_eq]
theorem chart_exists {R K E : Type} {B : Type*} [CommRing R] [IsDomain R]
    [CommRing B] [Algebra A B] [CharZero R]
    (U : Submonoid A) [IsLocalization U B]
    (hu : ∀ a ∈ U, ∃ n : ℕ, 0 < n ∧ a = n)
    (F : Finset A) (h : A →+* R) (onto : Function.Surjective h)
    (ker : ∀ a, h a = 0 ↔ algebraMap A B a ∈ rational (algebraMap A B) F)
    [Field K] [CharZero K] [Field E] [Algebra R K] [IsFractionRing R K]
    [Algebra K E] [Algebra.IsAlgebraic K E]
    (a : τ → Option ι → Option ι → A) (y : ι → E)
    (hy : ∀ t, form (a t) ((algebraMap K E).comp ((algebraMap R K).comp h)) 1 y = 0) :
    ∃ q d, algebraMap A B q ∉ rational (algebraMap A B) F ∧ chartTest a F q d = true := by
  obtain ⟨L,hd,v,hv⟩ := finite_tuple ((algebraMap R K).comp h) a y hy
  let _ : FiniteDimensional K L := hd
  obtain ⟨q,hq,M,hm,hn,w,hw⟩ := chart_data (K := K) U hu F h onto ker a v hv
  choose u he using hw
  refine ⟨q,(M,w,u),hq,?_⟩
  rw [chartTest,decide_eq_true_eq]
  exact ⟨hm.leadingCoeff,hn,he⟩

end Q473Plus.Lie.Greenberg

