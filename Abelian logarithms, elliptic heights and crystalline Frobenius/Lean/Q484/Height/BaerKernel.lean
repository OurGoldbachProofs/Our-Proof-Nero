import Q484.Height.BaerDifference

namespace Q484.Height

variable {A M U V W : Type} [AddCommGroup A] [AddCommGroup M]
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  (p : U →+ A) (s : V →+ A) (r : W →+ A)
  (i : M →+ U) (j : M →+ V) (k : M →+ W)
  (ep : ∀ u, p u = 0 ↔ ∃ a, i a = u)
  (es : ∀ v, s v = 0 ↔ ∃ b, j b = v)

def baerVertical (a b : M) : baerFibre p s :=
  ⟨(i a, j b), ((ep _).mpr ⟨a,rfl⟩).trans ((es _).mpr ⟨b,rfl⟩).symm⟩

def baerAnti : M →+ baerFibre p s where
  toFun a := baerVertical p s i j ep es a (-a)
  map_zero' := by
    apply Subtype.ext
    exact Prod.ext (map_zero i) (by change j (-0) = 0; simp)
  map_add' a b := by
    apply Subtype.ext
    exact Prod.ext (map_add i a b) (by
      change j (-(a+b)) = j (-a) + j (-b)
      rw [neg_add, map_add])

variable (F : baerFibre p s →+ W)
  (base : ∀ z, r (F z) = p z.val.1)
  (vertical : ∀ a b, F (baerVertical p s i j ep es a b) = k (a+b))

include base vertical in
theorem baer_surjective (hp : Function.Surjective p) (hs : Function.Surjective s)
    (er : ∀ w, r w = 0 ↔ ∃ c, k c = w) : Function.Surjective F := by
  intro w
  obtain ⟨u, hu⟩ := hp (r w)
  obtain ⟨v, hv⟩ := hs (r w)
  let z : baerFibre p s := ⟨(u,v),hu.trans hv.symm⟩
  have hz : r (F z) = r w := (base z).trans hu
  obtain ⟨c,hc⟩ := (er (w - F z)).mp (by rw [map_sub,hz,sub_self])
  exact ⟨baerVertical p s i j ep es c 0 + z, by
    rw [map_add,vertical,add_zero,hc,sub_add_cancel]⟩

include base vertical in
theorem baer_kernel (hk : Function.Injective k) :
    F.ker = (baerAnti p s i j ep es).range := by
  ext z
  constructor
  · intro hz
    change F z = 0 at hz
    have hu : p z.val.1 = 0 := by rw [← base z,hz,map_zero]
    have hv : s z.val.2 = 0 := (show p z.val.1 = s z.val.2 from z.property).symm.trans hu
    obtain ⟨a,ha⟩ := (ep _).mp hu
    obtain ⟨b,hb⟩ := (es _).mp hv
    have h : baerVertical p s i j ep es a b = z := Subtype.ext (Prod.ext ha hb)
    have hab : a+b = 0 := hk (by rw [← vertical,h,hz,map_zero])
    have hb' : b = -a := eq_neg_of_add_eq_zero_left (by rw [add_comm, hab])
    subst b
    exact ⟨a,h⟩
  · rintro ⟨a,rfl⟩
    change F (baerVertical p s i j ep es a (-a)) = 0
    rw [vertical,add_neg_cancel,map_zero]

include base vertical in
noncomputable def baerQuotientEquiv (hp : Function.Surjective p) (hs : Function.Surjective s)
    (er : ∀ w, r w = 0 ↔ ∃ c, k c = w) (hk : Function.Injective k) :
    (baerFibre p s ⧸ (baerAnti p s i j ep es).range) ≃+ W := by
  rw [← baer_kernel p s r i j k ep es F base vertical hk]
  exact QuotientAddGroup.quotientKerEquivOfSurjective F
    (baer_surjective p s r i j k ep es F base vertical hp hs er)

end Q484.Height