import Q484.Crystal.KahlerTotal

namespace Q484.Crystal
noncomputable section
section
variable {R A B C D A' B' C' D' : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C'] [AddCommGroup D'] [Module R D']

structure ChartSquare (R A B C D : Type*) [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] where
  d : A →ₗ[R] B
  e : C →ₗ[R] D
  r : A →ₗ[R] C
  s : B →ₗ[R] D
  comm : ∀ x, s (d x) = e (r x)

namespace ChartSquare
variable (X : ChartSquare R A B C D) (Y : ChartSquare R A' B' C' D')

def next : B × C →ₗ[R] D :=
  X.s.comp (LinearMap.fst R B C) - X.e.comp (LinearMap.snd R B C)

theorem square (a : A) : X.next ((X.d.prod X.r) a) = 0 :=
  sub_eq_zero.mpr (X.comm a)

abbrev H1 := LinearMap.ker X.next ⧸ cechBoundaries (X.d.prod X.r) X.next X.square

structure Comparison where
  a : A →ₗ[R] A'
  b : B →ₗ[R] B'
  c : C →ₗ[R] C'
  f : D →ₗ[R] D'
  dcomm : ∀ x, b (X.d x) = Y.d (a x)
  ecomm : ∀ z, f (X.e z) = Y.e (c z)
  rcomm : ∀ x, c (X.r x) = Y.r (a x)
  scomm : ∀ y, f (X.s y) = Y.s (b y)
  liftB : ∀ y, ∃ t x, b t - y = Y.d x
  detectB : ∀ t x, b t = Y.d x → ∃ u, X.d u = t
  liftA : ∀ x, Y.d x = 0 → ∃ u, X.d u = 0 ∧ a u = x
  detectD : ∀ t x, f t = Y.e x → ∃ u, X.e u = t
  liftC : ∀ x, Y.e x = 0 → ∃ u, X.e u = 0 ∧ c u = x
  detectC : ∀ u, X.e u = 0 → c u = 0 → u = 0

variable {X Y}

def compare (p : Comparison X Y) : X.H1 ≃ₗ[R] Y.H1 := by
  refine cechH1LocalEquiv _ _ _ _ X.square Y.square p.a (p.b.prodMap p.c) p.f ?_ ?_ ?_ ?_
  · intro x
    exact Prod.ext (p.dcomm x) (p.rcomm x)
  · rintro ⟨y,z⟩
    change p.f (X.s y - X.e z) = Y.s (p.b y) - Y.e (p.c z)
    rw [map_sub,p.scomm,p.ecomm]
  · rintro ⟨y,z⟩ h
    change Y.s y - Y.e z = 0 at h
    obtain ⟨t,x,hx⟩ := p.liftB y
    have ht : p.f (X.s t) = Y.e (Y.r x + z) := by
      rw [p.scomm,sub_eq_iff_eq_add.mp hx,map_add,Y.comm,sub_eq_zero.mp h,map_add]
    obtain ⟨u,hu⟩ := p.detectD _ _ ht
    obtain ⟨w,hw,hc⟩ := p.liftC (Y.r x + z - p.c u)
      (by rw [map_sub,← p.ecomm,hu,ht,sub_self])
    refine ⟨(t,w+u),x,?_,Prod.ext hx ?_⟩
    · change X.s t - X.e (w + u) = 0
      rw [map_add,hw,zero_add,hu,sub_self]
    · change p.c (w + u) - z = Y.r x
      rw [map_add,hc]; abel
  · rintro ⟨t,u⟩ x ht hx
    change X.s t - X.e u = 0 at ht
    obtain ⟨y,hy⟩ := p.detectB t x (congrArg Prod.fst hx)
    have hu : p.c u = Y.r x := congrArg Prod.snd hx
    obtain ⟨w,hw,ha⟩ := p.liftA (x - p.a y)
      (by rw [map_sub,← p.dcomm,hy,show p.b t = Y.d x from congrArg Prod.fst hx,sub_self])
    refine ⟨w+y,Prod.ext ?_ ?_⟩
    · change X.d (w+y) = t
      rw [map_add,hw,zero_add,hy]
    · change X.r (w+y) = u
      apply sub_eq_zero.mp
      apply p.detectC
      · rw [map_sub,← X.comm,map_add,hw,zero_add,hy,ht]
      · rw [map_sub,p.rcomm,map_add,ha,sub_add_cancel,hu,sub_self]

theorem compare_mk (p : Comparison X Y) (z : LinearMap.ker X.next) :
    ∃ w : LinearMap.ker Y.next, w.val = (p.b z.val.1, p.c z.val.2) ∧
      compare p (Submodule.Quotient.mk z) = Submodule.Quotient.mk w := by
  refine ⟨⟨(p.b z.val.1,p.c z.val.2),?_⟩,rfl,rfl⟩
  change Y.s (p.b z.val.1) - Y.e (p.c z.val.2) = 0
  rw [← p.scomm,← p.ecomm,← map_sub]
  exact (congrArg p.f (LinearMap.mem_ker.mp z.property)).trans (map_zero _)

theorem compare_natural (p : Comparison X Y)
    (u : X.H1 →ₗ[R] X.H1) (v : Y.H1 →ₗ[R] Y.H1)
    (a : B × C →ₗ[R] B × C) (b : B' × C' →ₗ[R] B' × C')
    (hu : ∀ z : LinearMap.ker X.next, ∃ w : LinearMap.ker X.next,
      w.val = a z.val ∧ u (Submodule.Quotient.mk z) = Submodule.Quotient.mk w)
    (hv : ∀ z : LinearMap.ker Y.next, ∃ w : LinearMap.ker Y.next,
      w.val = b z.val ∧ v (Submodule.Quotient.mk z) = Submodule.Quotient.mk w)
    (comm : ∀ z : LinearMap.ker X.next, ∃ t,
      (p.b (a z.val).1,p.c (a z.val).2) - b (p.b z.val.1,p.c z.val.2) =
        (Y.d.prod Y.r) t)
    (x : X.H1) : compare p (u x) = v (compare p x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ z =>
    obtain ⟨w,hw,hu'⟩ := hu z
    obtain ⟨t,ht,he⟩ := compare_mk p z
    obtain ⟨m,hm,hv'⟩ := hv t
    obtain ⟨n,hn,hf⟩ := compare_mk p w
    rw [hu',hf,he,hv',Submodule.Quotient.eq]
    obtain ⟨r,hr⟩ := comm z
    refine ⟨r,Subtype.ext ?_⟩
    change (Y.d.prod Y.r) r = n.val - m.val
    rw [hn,hw,hm,ht,hr]

end ChartSquare
end

open KaehlerDifferential
universe u
variable (R : Type*) [CommRing R] (B C T : Type u)
  [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

def kahlerChartSquare : ChartSquare R (B × C) (Ω[B⁄R] × Ω[C⁄R]) T Ω[T⁄R] where
  d := (D R B).toLinearMap.prodMap (D R C).toLinearMap
  e := (D R T).toLinearMap
  r := ((IsScalarTower.toAlgHom R B T).toLinearMap.comp (LinearMap.fst R B C)) -
    ((IsScalarTower.toAlgHom R C T).toLinearMap.comp (LinearMap.snd R B C))
  s := (((KaehlerDifferential.map R R B T).restrictScalars R).comp (LinearMap.fst R _ _)) -
    (((KaehlerDifferential.map R R C T).restrictScalars R).comp (LinearMap.snd R _ _))
  comm x := sub_eq_zero.mp (kahlerTotalSquare R B C T x)

def kahlerChartH1 : (kahlerChartSquare R B C T).H1 ≃ₗ[R]
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) :=
  LinearEquiv.refl R _

end
end Q484.Crystal
