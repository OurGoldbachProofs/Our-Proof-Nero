import Q484.Crystal.TraceTransportAtlasCharts
import Q484.Crystal.TraceTransportAtlasLocalize
namespace Q484.Crystal.TracePathAtlas
open TrivSqZeroExt KaehlerDifferential
universe u
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {I : Ideal A} {N : ℕ} {J : Type*}
  (P : TracePathAtlas R A B I N J) (h : DividedPowers I)
  (pos : 0 < N) (hN : (N : A) = 0)

variable [Module Aᵐᵒᵖ Ω[A⁄R]] [IsCentralScalar A Ω[A⁄R]]
  (Q : TracePathAtlas R (TrivSqZeroExt A Ω[A⁄R]) B (splitIdeal I Ω[A⁄R]) N (Bool × J))
  (hN' : (N : TrivSqZeroExt A Ω[A⁄R]) = 0)
  (left : ∀ i x, Q.f (false,i) x = algebraMap A (TrivSqZeroExt A Ω[A⁄R]) (P.f i x))
  (right : ∀ i x, Q.f (true,i) x = splitGraph (D R A) (P.f i x))
  (tiny : ∀ i, (Q.ev (false,i) (true,i) (AdjoinRoot.root _)).fst = 0)

  [IsScalarTower R Aᵐᵒᵖ Ω[A⁄R]]
  {D₀ : Ideal R} (g : DividedPowers D₀)
  (base : I = D₀.map (algebraMap R A)) (pd : g.IsDPMorphism h (algebraMap R A))
  (p₀ : ∀ i, (traceTruncBase N (traceGraphAlg (0 : Derivation R A Ω[A⁄R]))).comp
    (P.path i) = Q.path (false,i))
  (p₁ : ∀ i, (traceTruncBase N (traceGraphAlg (D R A))).comp
    (P.path i) = Q.path (true,i))
  (c₀ : ∀ i j, traceGraphAlg (0 : Derivation R A Ω[A⁄R]) (P.ev i j (AdjoinRoot.root _)) =
    Q.ev (false,i) (false,j) (AdjoinRoot.root _))
  (c₁ : ∀ i j, traceGraphAlg (D R A) (P.ev i j (AdjoinRoot.root _)) =
    Q.ev (true,i) (true,j) (AdjoinRoot.root _))

variable (C : Type u) [CommRing C] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
  (y : B) [IsLocalization.Away y C] (hy : ∀ i, IsUnit (P.f i y))

include hN' left right tiny base pd p₀ p₁ c₀ c₁ in
theorem primitive_of_localized_charts :
    ∃ E : PrimitiveSystem R C A J, E.f = (P.localize C y hy).f ∧
      E.integral = (P.localize C y hy).integral h pos hN ∧
      ∀ i x z, E.pull i (x • D R C z) =
        (P.localize C y hy).f i x • D R A ((P.localize C y hy).f i z) := by
  have hq : ∀ j, IsUnit (Q.f j y) := by
    rintro ⟨b,i⟩
    cases b with
    | false => rw [left]; exact (hy i).map _
    | true => rw [right]; exact (hy i).map _
  have lift : ∀ (v : A →ₐ[R] TrivSqZeroExt A Ω[A⁄R]) (b : Bool) (i : J),
      (∀ x, Q.f (b,i) x = v (P.f i x)) →
      (Q.localize C y hq).f (b,i) = v.comp ((P.localize C y hy).f i) := by
    intro v b i he
    apply IsLocalization.algHom_ext (Submonoid.powers y)
    apply AlgHom.ext
    intro x
    change (Q.localize C y hq).f (b,i) (algebraMap B C x) =
      v ((P.localize C y hy).f i (algebraMap B C x))
    rw [localize_f, localize_f, he]
  have paths : ∀ (v : A →ₐ[R] TrivSqZeroExt A Ω[A⁄R]) (b : Bool) (i : J),
      (traceTruncBase N v).comp (P.path i) = Q.path (b,i) →
      (traceTruncBase N v).comp ((P.localize C y hy).path i) =
        (Q.localize C y hq).path (b,i) := by
    intro v b i he
    apply IsLocalization.algHom_ext (Submonoid.powers y)
    apply AlgHom.ext
    intro x
    change traceTruncBase N v ((P.localize C y hy).path i (algebraMap B C x)) =
      (Q.localize C y hq).path (b,i) (algebraMap B C x)
    rw [localize_path, localize_path]
    exact DFunLike.congr_fun he x
  refine (P.localize C y hy).primitive_of_charts h pos hN (Q.localize C y hq) hN'
    ?_ ?_ tiny g base pd (fun i => paths _ false i (p₀ i))
      (fun i => paths _ true i (p₁ i)) c₀ c₁
  · intro i x
    exact DFunLike.congr_fun (lift (inlAlgHom R A Ω[A⁄R]) false i (left i)) x
  · intro i x
    exact DFunLike.congr_fun (lift (traceGraphAlg (D R A)) true i (right i)) x

end Q484.Crystal.TracePathAtlas

