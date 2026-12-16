import Q484.Mixed.PowerGraph
import Q484.Mixed.Units
import Q484.Mixed.NormalizedLog

namespace Q484.Height

variable (p : ℕ) [Fact p.Prime]

/-- A local logarithm on any sufficiently deep subgroup of units
extends uniquely with the normalization log(p) = 0. -/
theorem bernardi_branch (U : Subgroup ℚ_[p]ˣ)
    (unitNorm : ∀ d : U, ‖((d : ℚ_[p]ˣ) : ℚ_[p])‖ = 1)
    (ε : ℝ) (he : 0 < ε) (disk : ∀ x : ℚ_[p]ˣ, ‖(x : ℚ_[p]) - 1‖ < ε → x ∈ U)
    (L : U →* Multiplicative ℚ_[p]) :
    ∃! f : ℚ_[p]ˣ →* Multiplicative ℚ_[p],
      (∀ x : ℚ_[p]ˣ, (x : ℚ_[p]) = p → f x = 1) ∧ ∀ d : U, f d.val = L d := by
  have hp : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  let S := fun (x : ℚ_[p]ˣ) (a : ℚ_[p]) => ∃ (z : ℤ) (d : U),
    (L d).toAdd = a ∧ (x : ℚ_[p]) = (p : ℚ_[p]) ^ z * ((d : ℚ_[p]ˣ) : ℚ_[p])
  have mul : ∀ x y a b, S x a → S y b → S (x*y) (a+b) := by
    rintro x y a b ⟨z,d,rfl,hx⟩ ⟨w,e,rfl,hy⟩
    refine ⟨z+w,d*e,by rw [map_mul]; rfl,?_⟩
    rw [Units.val_mul, hx, hy, zpow_add₀ hp, Subgroup.coe_mul, Units.val_mul]
    ring
  have cover : ∀ x, ∃ n : ℕ, 0 < n ∧ ∃ a, S (x^n) a := by
    intro x
    let z := (x : ℚ_[p]).valuation
    let t := x / (Units.mk0 (p : ℚ_[p]) hp)^z
    have ht : (t : ℚ_[p]) = (x : ℚ_[p]) / (p : ℚ_[p])^z := by
      simp [t, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
    have hn : ‖(t : ℚ_[p])‖ = 1 := by
      rw [ht, norm_div, norm_zpow, Padic.norm_p, inv_zpow, ← zpow_neg,
        ← Padic.norm_eq_zpow_neg_valuation x.ne_zero, div_self (norm_ne_zero_iff.mpr x.ne_zero)]
    obtain ⟨n,hn',_,h⟩ := Q484.Mixed.exists_common_unit_power (fun _ : Unit => (t : ℚ_[p]))
      (fun _ => hn) 1 Nat.one_pos ε he
    let d : U := ⟨t^n, disk _ (by simpa only [Units.val_pow_eq_pow_val] using h ())⟩
    refine ⟨n,hn',(L d).toAdd,z*(n : ℤ),d,rfl,?_⟩
    change ((x^n : ℚ_[p]ˣ) : ℚ_[p]) = _ * ((t^n : ℚ_[p]ˣ) : ℚ_[p])
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ht, zpow_mul, zpow_natCast,
      div_pow, mul_div_cancel₀ _ (pow_ne_zero n (zpow_ne_zero z hp))]
  have single : ∀ x a b, S x a → S x b → a = b := by
    rintro x a b ⟨z,d,rfl,hx⟩ ⟨w,e,rfl,hy⟩
    have h := hx.symm.trans hy
    have heq := congrArg (fun y : ℚ_[p] => Real.log ‖y‖) h
    simp only [norm_mul, norm_zpow, unitNorm, mul_one, Real.log_zpow] at heq
    have zw : z = w := by
      exact_mod_cast mul_right_cancel₀ (Real.log_neg (norm_pos_iff.mpr hp) Padic.norm_p_lt_one).ne heq
    subst w
    have de : d = e := Subtype.ext (Units.ext (mul_left_cancel₀ (zpow_ne_zero z hp) h))
    rw [de]
  obtain ⟨f,hf,uniq⟩ := Q484.Mixed.powerGraph S mul cover single
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro x hx
    exact hf x 0 ⟨1,1,by simp,by simp [hx]⟩
  · intro d
    exact hf d.val (L d).toAdd ⟨0,d,rfl,by simp⟩
  · intro g hg
    apply uniq
    rintro x a ⟨z,d,rfl,hx⟩
    have eq : x = (Units.mk0 (p : ℚ_[p]) hp)^z * d.val := by
      apply Units.ext
      simpa only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0] using hx
    rw [eq, map_mul, map_zpow, hg.1 _ rfl, one_zpow, one_mul, hg.2]
    rfl

open Q484.Mixed NormedSpace Filter Topology

private theorem bernardi_disk_branch (D : AddSubgroup ℚ_[p])
    (E : D →+ Additive ℚ_[p]ˣ) (hi : Function.Injective E)
    (hn : ∀ d, ‖((E d).toMul : ℚ_[p])‖ = 1)
    (ε : ℝ) (he : 0 < ε)
    (hs : ∀ y : ℚ_[p], ‖y - 1‖ < ε → ∃ d, ((E d).toMul : ℚ_[p]) = y) :
    ∃! f : ℚ_[p]ˣ →* Multiplicative ℚ_[p], ∀ (x : ℚ_[p]ˣ) (z : ℤ) (d : D),
      (x : ℚ_[p]) = (p : ℚ_[p]) ^ z * ((E d).toMul : ℚ_[p]) →
        f x = Multiplicative.ofAdd (d : ℚ_[p]) := by
  let e : Multiplicative D →* ℚ_[p]ˣ :=
    { toFun := fun d => (E d.toAdd).toMul
      map_one' := congrArg Additive.toMul (map_zero E)
      map_mul' := fun a b => congrArg Additive.toMul (map_add E a.toAdd b.toAdd) }
  have inj : Function.Injective e := fun _ _ h =>
    Multiplicative.toAdd.injective (hi (Additive.toMul.injective h))
  let r : Multiplicative D ≃* e.range :=
    MulEquiv.ofBijective (e.codRestrict e.range fun x => ⟨x, rfl⟩)
      ⟨fun _ _ h => inj (Subtype.ext_iff.mp h), by
        rintro ⟨_,a,rfl⟩
        exact ⟨a,rfl⟩⟩
  let L : e.range →* Multiplicative ℚ_[p] :=
    { toFun := fun x => Multiplicative.ofAdd ((r.symm x).toAdd : ℚ_[p])
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro x y; rw [map_mul]; rfl }
  have un : ∀ d : e.range, ‖((d : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 := by
    rintro ⟨_,a,rfl⟩
    exact hn a.toAdd
  have disk : ∀ x : ℚ_[p]ˣ, ‖(x : ℚ_[p]) - 1‖ < ε → x ∈ e.range := by
    intro x hx
    obtain ⟨d, hd⟩ := hs _ hx
    exact ⟨Multiplicative.ofAdd d, Units.ext hd⟩
  obtain ⟨f,hf,uniq⟩ := bernardi_branch p e.range un ε he disk L
  have hp : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  refine ⟨f,?_,?_⟩
  · intro x z d hx
    have eq : x = (Units.mk0 (p : ℚ_[p]) hp)^z * (r (Multiplicative.ofAdd d)).val := by
      apply Units.ext
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      exact hx
    rw [eq, map_mul, map_zpow, hf.1 _ rfl, one_zpow, one_mul, hf.2]
    change Multiplicative.ofAdd ((r.symm (r (Multiplicative.ofAdd d))).toAdd : ℚ_[p]) = _
    rw [r.symm_apply_apply]
    rfl
  · intro g hg
    apply uniq
    constructor
    · intro x hx
      exact hg x 1 0 (by rw [hx, zpow_one, map_zero]; exact (mul_one _).symm)
    · intro d
      obtain ⟨a,rfl⟩ := r.surjective d
      change g _ = Multiplicative.ofAdd ((r.symm (r a)).toAdd : ℚ_[p])
      rw [r.symm_apply_apply]
      exact hg _ 0 a.toAdd (by rw [zpow_zero, one_mul]; rfl)

theorem bernardi_log_exists_unique :
    ∃! f : ℚ_[p]ˣ →* Multiplicative ℚ_[p], NormalizedLog p (RingHom.id ℚ_[p]) f := by
  obtain ⟨U,hu,hi,ho⟩ := padic_exp_local_inverse p ℚ_[p]
  have on_disk (V : Set ℚ_[p]) (hv : V ∈ 𝓝 (0 : ℚ_[p])) :
      ∃ D : AddSubgroup ℚ_[p], (↑D : Set ℚ_[p]) ∈ 𝓝 0 ∧ (↑D : Set ℚ_[p]) ⊆ V ∧
        ∃! f : ℚ_[p]ˣ →* Multiplicative ℚ_[p], ∀ (x : ℚ_[p]ˣ) (z : ℤ) (d : D),
          (x : ℚ_[p]) = (p : ℚ_[p]) ^ z * exp (d : ℚ_[p]) →
          f x = Multiplicative.ofAdd (d : ℚ_[p]) := by
    obtain ⟨D,hd,hv',hr,hinj,hn,ε,hε,hs⟩ := good_exp_disk
      (padic_exp_radius_pos p ℚ_[p]) (padic_exp_continuousAt p ℚ_[p]) hu hi ho hv
    exact ⟨D,hd,hv',bernardi_disk_branch p D (analyticDiskExp D hr) hinj hn ε hε hs⟩
  obtain ⟨D,hd,_,f,hf,_⟩ := on_disk _ Filter.univ_mem
  have h : NormalizedLog p (RingHom.id ℚ_[p]) f := by
    filter_upwards [hd] with d hmem
    exact fun x z => hf x z ⟨d,hmem⟩
  refine ⟨f,h,?_⟩
  intro g hg
  obtain ⟨D',_,sub,uniq⟩ := on_disk _ (inter_mem hg h)
  exact uniq.unique (fun x z d => (sub d.property).1 x z) (fun x z d => (sub d.property).2 x z)

end Q484.Height
