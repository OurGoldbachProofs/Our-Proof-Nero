import Q484.Curve.TraceBridge
import Q484.Rank.OpenLattice

namespace Q484.Curve

open Module

noncomputable section
variable {G : Type*} [AddCommGroup G]

def twiceHom (G : Type*) [AddCommGroup G] : G →+ G :=
  AddMonoidHom.id G + AddMonoidHom.id G

/-- Count the index of twice the lattice first inside the lattice and
then inside the image of doubling. This requires no splitting of the
finite quotient by the lattice. -/
theorem twiceIndex {M : Type*} [AddCommGroup M] (i : M →+ G)
    (hi : Function.Injective i) (hf : i.range.index ≠ 0)
    (ht : ∀ x : M, x + x = 0 → x = 0) :
    Nat.card (ModTwo G) = (doubles M).index * Nat.card (twiceHom G).ker := by
  let H := i.range
  let f := twiceHom G
  have hd : H ⊓ f.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    change i x + i x = 0 at hx
    have hz : x + x = 0 := hi (by rw [map_add, hx, map_zero])
    change i x = 0
    rw [ht x hz, map_zero]
  have he := H.relIndex_mul_card f.ker
  rw [hd, AddSubgroup.card_bot, mul_one] at he
  have hj := AddSubgroup.relIndex_mul_index (show H ≤ H ⊔ f.ker from le_sup_left)
  rw [AddSubgroup.relIndex_sup_left, he] at hj
  have hm : H.map f = (doubles M).map i := by
    ext y
    constructor
    · rintro ⟨_, ⟨x,rfl⟩,rfl⟩
      exact ⟨x+x, ⟨x,rfl⟩, map_add i x x⟩
    · rintro ⟨_, ⟨x,rfl⟩,rfl⟩
      exact ⟨i x, ⟨x,rfl⟩, (map_add i x x).symm⟩
  have hc := H.index_map f
  rw [hm, AddSubgroup.index_map_of_injective _ hi] at hc
  have hn : (H ⊔ f.ker).index ≠ 0 := by
    intro h
    rw [h,mul_zero] at hj
    exact hf hj.symm
  change f.range.index = _
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
  rw [← hc, show i.range.index = Nat.card f.ker * (H ⊔ f.ker).index from hj.symm]
  change _ = _ * (_ * Nat.card f.ker)
  ac_rfl

theorem latticeTwoDimension {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (red : R →+* ZMod 2) (ker : ∀ x, red x = 0 ↔ (2 : R) ∣ x)
    {d : ℕ} (i : (Fin d → R) →+ G) (hi : Function.Injective i)
    (hf : i.range.index ≠ 0) (tors : Nat.card (twiceHom G).ker = 4) :
    finrank (ZMod 2) (ModTwo G) = d + 2 := by
  let q : (Fin d → R) →+ (Fin d → ZMod 2) :=
    { toFun := fun x j => red (x j)
      map_zero' := by ext j; exact map_zero red
      map_add' := by intro x y; ext j; exact map_add red _ _ }
  have hq : Function.Surjective q := by
    intro x
    refine ⟨fun j => ((x j).val : R), ?_⟩
    funext j
    exact (map_natCast red _).trans (ZMod.natCast_zmod_val (x j))
  have hk : doubles (Fin d → R) = q.ker := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      change q (y + y) = 0
      funext j
      exact (ker _).mpr ⟨y j, (two_mul _).symm⟩
    · intro hx
      have h : ∀ j, ∃ y, x j = 2 * y :=
        fun j => (ker _).mp (congrFun (show q x = 0 from hx) j)
      choose y hy using h
      refine ⟨y, ?_⟩
      funext j
      exact (two_mul (y j)).symm.trans (hy j).symm
  have ht : ∀ x : Fin d → R, x + x = 0 → x = 0 := by
    intro x hx
    funext j
    exact (mul_eq_zero.mp ((two_mul (x j)).trans (congrFun hx j))).resolve_left (by norm_num)
  have hc := twiceIndex i hi hf ht
  rw [hk, AddSubgroup.index_ker, q.range_eq_top_of_surjective hq, AddSubgroup.card_top,
    Nat.card_fun, show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card], Nat.card_fin, tors] at hc
  have : Finite (ModTwo G) := Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  let e := Module.finBasis (ZMod 2) (ModTwo G)
  have h := Nat.card_congr e.equivFun.toEquiv
  rw [hc, Nat.card_fun, show Nat.card (ZMod 2) = 2 by rw [Nat.card_eq_fintype_card, ZMod.card], Nat.card_fin] at h
  apply Nat.pow_right_injective (show 1 < 2 by decide)
  change 2 ^ finrank (ZMod 2) (ModTwo G) = (2 : ℕ) ^ (d + 2)
  rw [pow_add]
  exact h.symm

theorem localTwoDimension {d : ℕ} (i : (Fin d → ℤ_[2]) →+ G)
    (hi : Function.Injective i) (hf : i.range.index ≠ 0)
    (tors : Nat.card (twiceHom G).ker = 4) :
    finrank (ZMod 2) (ModTwo G) = d + 2 := by
  apply latticeTwoDimension PadicInt.toZMod _ i hi hf tors
  intro x
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num


theorem cubicTwoTorsion {K : Type*} [Field K] [CharZero K]
    (xy : G → Option (K × K)) (inj : Function.Injective xy)
    (origin : xy 0 = none)
    (neg : ∀ P x y, xy P = some (x,y) → xy (-P) = some (x,-y))
    (curve : ∀ P x y, xy P = some (x,y) → y^2 = x^3 - x)
    (p q r : G) (hp : xy p = some (0,0)) (hq : xy q = some (1,0))
    (hr : xy r = some (-1,0)) :
    Nat.card (twiceHom G).ker = 4 := by
  classical
  have aux : ∀ P x, xy P = some (x,0) → P ∈ (twiceHom G).ker := by
    intro P x h
    have e : -P = P := inj (by rw [neg P x 0 h, neg_zero, h])
    change P + P = 0
    exact neg_eq_iff_add_eq_zero.mp e
  have he : ((twiceHom G).ker : Set G) = ↑({0,p,q,r} : Finset G) := by
    ext P
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have e : -P = P := neg_eq_iff_add_eq_zero.mpr (show P + P = 0 from h)
      rcases hxy : xy P with _ | ⟨x,y⟩
      · exact .inl (inj (hxy.trans origin.symm))
      have hn := neg P x y hxy
      rw [e,hxy,Option.some.injEq,Prod.mk.injEq] at hn
      have hy : y = 0 := by
        apply (mul_eq_zero.mp (show (2 : K) * y = 0 by
          rw [two_mul, ← sub_neg_eq_add, ← hn.2, sub_self])).resolve_left
        norm_num
      subst y
      have hz : x * (x-1) * (x+1) = 0 := by
        linear_combination -(curve P x 0 hxy)
      rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hz
      rcases hz with (h|h)|h <;> subst x
      · exact .inr (.inl (inj (hxy.trans hp.symm)))
      · exact .inr (.inr (.inl (inj (hxy.trans hq.symm))))
      · exact .inr (.inr (.inr (inj (hxy.trans hr.symm))))
    · rintro (rfl|rfl|rfl|rfl)
      · exact (twiceHom G).ker.zero_mem
      · exact aux _ _ hp
      · exact aux _ _ hq
      · exact aux _ _ hr
  change Nat.card ↥((twiceHom G).ker : Set G) = 4
  rw [he]
  change Nat.card ↥({0,p,q,r} : Finset G) = 4
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have nz : ∀ P x, xy P = some (x,0) → (0 : G) ≠ P := by
    intro P x h h'
    rw [← h', origin] at h
    contradiction
  have pq : p ≠ q := by intro h; rw [h,hq] at hp; norm_num at hp
  have pr : p ≠ r := by intro h; rw [h,hr] at hp; norm_num at hp
  have qr : q ≠ r := by intro h; rw [h,hr] at hq; norm_num at hq
  simp [Finset.card_insert_of_notMem, nz _ _ hp, nz _ _ hq, nz _ _ hr, pq, pr, qr]

end
end Q484.Curve
