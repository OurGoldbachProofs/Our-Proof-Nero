import Q484.Crystal.TraceTransportBasisCech

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

structure TraceCechGap (R B C T : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T] (h : T) : Prop where
  injective : Function.Injective (algebraMap R B)
  kernel : ∀ b c, algebraMap B T b = algebraMap C T c →
    ∃ r : R, b = algebraMap R B r ∧ c = algebraMap R C r
  span : ∀ t : T, ∃ (s : R) (b : B) (c : C), t = s • h + (algebraMap B T b - algebraMap C T c)
  detect : ∀ (s : R) (b : B) (c : C), s • h = algebraMap B T b - algebraMap C T c → s = 0

noncomputable def trace_cech_basis_of_gap
    (ω : Ω[B⁄R]) (v : Ω[C⁄R]) (η : Ω[B⁄R]) (e : Ω[C⁄R]) (h : T)
    (gap : TraceCechGap R B C T h)
    (regular : KaehlerDifferential.map R R B T ω = KaehlerDifferential.map R R C T v)
    (closed : KaehlerDifferential.map R R B T η - KaehlerDifferential.map R R C T e = D R T h)
    (left : Function.Bijective fun x : B => x • ω)
    (right : Function.Surjective fun y : C => y • v)
    (overlap : Function.Injective fun t : T => t • KaehlerDifferential.map R R B T ω) :
    TraceCechBasis R B C T where
  ω := ⟨((ω,v),0),by
    change KaehlerDifferential.map R R B T ω - KaehlerDifferential.map R R C T v - D R T 0 = 0
    rw [regular,map_zero,sub_self,sub_zero]⟩
  η := ⟨((η,e),h),by
    change KaehlerDifferential.map R R B T η - KaehlerDifferential.map R R C T e - D R T h = 0
    exact sub_eq_zero.mpr closed⟩
  regular := rfl
  decompose := by
    intro t
    obtain ⟨s,b,c,hbc⟩ := gap.span t
    exact ⟨s,(b,c),hbc⟩
  detect := fun s u => gap.detect s u.1 u.2
  constants := by
    rintro ⟨b,c⟩ eq
    change algebraMap B T b - algebraMap C T c = 0 at eq
    obtain ⟨r,rfl,rfl⟩ := gap.kernel _ _ (sub_eq_zero.mp eq)
    exact Prod.ext (Prod.ext ((D R B).map_algebraMap r) ((D R C).map_algebraMap r)) eq
  glue := by
    rintro ⟨⟨⟨x,y⟩,t⟩,hz⟩ ht
    change t = 0 at ht
    subst t
    obtain ⟨b,rfl⟩ := left.2 x
    obtain ⟨c,rfl⟩ := right y
    change KaehlerDifferential.map R R B T (b • ω) - KaehlerDifferential.map R R C T (c • v)
      - D R T 0 = 0 at hz
    rw [map_zero,sub_zero,map_smul,map_smul,← regular] at hz
    have eq : algebraMap B T b = algebraMap C T c := overlap (by
      dsimp only
      rw [algebraMap_smul,algebraMap_smul]
      exact sub_eq_zero.mp hz)
    obtain ⟨r,rfl,rfl⟩ := gap.kernel _ _ eq
    refine ⟨r,Subtype.ext ?_⟩
    change ((algebraMap R B r • ω,algebraMap R C r • v),(0:T)) = ((r • ω,r • v),r • (0:T))
    rw [algebraMap_smul,algebraMap_smul,smul_zero]
  faithful := by
    intro r eq
    have a : r • ω = 0 := congrArg (fun z : LinearMap.ker (kahlerTotalNext R B C T) =>
      z.val.1.1) eq
    apply gap.injective
    apply left.1
    change algebraMap R B r • ω = algebraMap R B 0 • ω
    rw [algebraMap_smul,a,map_zero,zero_smul]

end Q484.Crystal

