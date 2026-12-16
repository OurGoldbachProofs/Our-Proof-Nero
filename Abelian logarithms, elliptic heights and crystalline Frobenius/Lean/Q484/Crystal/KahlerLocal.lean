import Q484.Crystal.KahlerCech

namespace Q484.Crystal
open KaehlerDifferential

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

private theorem restrictAway {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module A X] [Module A Y] [Module B X] [Module B Y]
    [IsScalarTower A B X] [IsScalarTower A B Y]
    (a : A) (f : X →ₗ[B] Y)
    [IsLocalizedModule (.powers (algebraMap A B a)) f] :
    IsLocalizedModule (.powers a) (f.restrictScalars A) where
  map_units s := by
    obtain ⟨_, n, rfl⟩ := s
    have h := IsLocalizedModule.map_units (S := .powers (algebraMap A B a)) f
      ⟨_, n, rfl⟩
    rw [Module.End.isUnit_iff] at h ⊢
    change Function.Bijective (fun x : Y => a^n • x)
    change Function.Bijective (fun x : Y => (algebraMap A B a)^n • x) at h
    simpa only [← map_pow, algebraMap_smul] using h
  surj y := by
    obtain ⟨⟨x, _, n, rfl⟩, h⟩ := IsLocalizedModule.surj (.powers (algebraMap A B a)) f y
    refine ⟨⟨x, _, n, rfl⟩, ?_⟩
    change (algebraMap A B a)^n • y = f x at h
    change a^n • y = f x
    rwa [← map_pow, algebraMap_smul] at h
  exists_of_eq h := by
    obtain ⟨⟨_, n, rfl⟩, e⟩ := (IsLocalizedModule.eq_iff_exists
      (.powers (algebraMap A B a)) f).mp h
    refine ⟨⟨_, n, rfl⟩, ?_⟩
    simpa only [Submonoid.smul_def, ← map_pow, algebraMap_smul] using e

variable (R : Type*) [CommRing R] [Algebra R A] [Algebra R B] [IsScalarTower R A B]
    {C D' : Type*} [CommRing C] [CommRing D'] [Algebra R C] [Algebra R D']
    [Algebra A C] [Algebra A D'] [Algebra B D'] [Algebra C D']
    [IsScalarTower R A C] [IsScalarTower R A D'] [IsScalarTower R B D']
    [IsScalarTower R C D'] [IsScalarTower A B D'] [IsScalarTower A C D']

/-- Čech gluing for actual relative differentials on a two-open affine cover.
Only the coordinate rings and the localization towers are supplied. -/
theorem kahler_local_cech (a b : A) (hab : IsCoprime a b)
    [IsLocalization.Away a B] [IsLocalization.Away b C]
    [IsLocalization.Away (algebraMap A C a) D']
    (x : Ω[B⁄R]) (y : Ω[C⁄R])
    (h : KaehlerDifferential.map R R B D' x = KaehlerDifferential.map R R C D' y) :
    ∃! w : Ω[A⁄R], KaehlerDifferential.map R R A B w = x ∧
      KaehlerDifferential.map R R A C w = y := by
  have : IsLocalization.Away (algebraMap A B b) D' :=
    IsLocalization.Away.commutes B C D' a b
  let u := (KaehlerDifferential.map R R B D').restrictScalars A
  let v := (KaehlerDifferential.map R R C D').restrictScalars A
  have hu : IsLocalizedModule (.powers b) u :=
    restrictAway b (KaehlerDifferential.map R R B D')
  have hv : IsLocalizedModule (.powers a) v :=
    restrictAway a (KaehlerDifferential.map R R C D')
  have sq : u.comp (KaehlerDifferential.map R R A B) =
      v.comp (KaehlerDifferential.map R R A C) := by
    ext t
    change KaehlerDifferential.map R R B D' (KaehlerDifferential.map R R A B (D R A t)) =
      KaehlerDifferential.map R R C D' (KaehlerDifferential.map R R A C (D R A t))
    simp only [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply]
  exact module_cech a b hab (KaehlerDifferential.map R R A B)
    (KaehlerDifferential.map R R A C) u v (LinearMap.congr_fun sq) x y h

end Q484.Crystal
