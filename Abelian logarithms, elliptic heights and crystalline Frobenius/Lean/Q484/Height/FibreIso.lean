import Q484.Height.FibreRealization

namespace Q484.Height
variable {I A L X : Type} [LinearOrder I] [AddCommGroup A] [Field L] [AddCommGroup X]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  (π : ∀ j, H j →+ A) (ι : ∀ j, Additive Lˣ →+ H j)
  (hex : ∀ j y, π j y = 0 ↔ ∃ z, ι j z = y)
  (i : (PairIndex I → Additive Lˣ) →+ X) (p : X →+ (I → A)) (f : ∀ j, X →+ H j)
  (inj : ∀ j, Function.Injective (ι j)) (hp : Function.Surjective p)
  (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
  (first : ∀ j y, π j (f j y) = p y j.val.1)
  (tor : ∀ j z, f j (i z) = ι j (z j))

def fibreComparison (first : ∀ j y, π j (f j y) = p y j.val.1) : X →+ fibreGroup π where
  toFun y := ⟨(p y, fun j => f j y), fun j => first j y⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero p) (funext fun j => map_zero (f j)))
  map_add' x y := Subtype.ext (Prod.ext (map_add p x y) (funext fun j => map_add (f j) x y))

include inj hp exactness tor hex in
theorem fibreComparison_bijective : Function.Bijective (fibreComparison π p f first) := by
  constructor
  · intro x y h
    have he : fibreComparison π p f first (x-y) = 0 := by rw [map_sub,h,sub_self]
    have hz : p (x-y) = 0 := congrArg (fibreProjection π) he
    obtain ⟨z,hz⟩ := (exactness _).mp hz
    have hzero : z = 0 := by
      funext j
      apply inj j
      change ι j (z j) = ι j 0
      rw [← tor, hz, map_zero]
      exact congrArg (fibreComponent π j) he
    exact sub_eq_zero.mp (hz.symm.trans (by rw [hzero,map_zero]))
  · intro y
    obtain ⟨x,hx⟩ := hp y.val.1
    have lift (j : PairIndex I) : ∃ t, ι j t = y.val.2 j - f j x := by
      apply (hex j _).mp
      rw [map_sub, y.property j, first, hx, sub_self]
    choose z hz using lift
    have hpi := (exactness (i z)).mpr ⟨z,rfl⟩
    refine ⟨i z + x, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change p (i z + x) = y.val.1
      rw [map_add,hpi,zero_add,hx]
    · funext j
      change f j (i z + x) = y.val.2 j
      rw [map_add, tor, hz, sub_add_cancel]

variable {Γ : Type*} [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ X]
  [∀ j, DistribMulAction Γ (H j)]

include inj hp exactness first tor in
theorem fibre_iso (pr : ∀ (g : Γ) j y, π j (g • y) = g • π j y)
    (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (act : ∀ (g : Γ) j y, f j (g • y) = g • f j y) :
    ∃ φ : X ≃+ fibreGroup π, realizedProjection π φ = p ∧
      (∀ j, realizedComponent π φ j = f j) ∧ realizedInjection π ι hex φ = i ∧
      (letI := fibreGalois π pr
       ∀ (g : Γ) y, φ (g • y) = g • φ y) := by
  let φ := AddEquiv.ofBijective (fibreComparison π p f first)
    (fibreComparison_bijective π ι hex i p f inj hp exactness first tor)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · exact AddMonoidHom.ext fun _ => rfl
  · intro j
    exact AddMonoidHom.ext fun _ => rfl
  · apply AddMonoidHom.ext
    intro z
    change φ.symm (fibreInjection π ι hex z) = i z
    apply φ.injective
    rw [φ.apply_symm_apply]
    exact Subtype.ext (Prod.ext ((exactness _).mpr ⟨z,rfl⟩).symm
      (funext fun j => (tor j z).symm))
  · letI := fibreGalois π pr
    intro g y
    exact Subtype.ext (Prod.ext (comm g y) (funext fun j => act g j y))

end Q484.Height
