import Q473Plus.Exact.QuotientSmith

noncomputable section
namespace Q473Plus.Exact
open Module Q473.PrimeBridge Q473.DepthBridge

def cyclicKernelEquiv (m k n : ℕ) (hm : 0 < m) (hk : 0 < k) (hn : n = m*k)
    (S : AddSubgroup (ZMod n)) (hS : ∀ x, x ∈ S ↔ (m : ZMod n) * x = 0) :
    S ≃+ ZMod m := by
  let f : ℤ →+ ZMod n :=
    { toFun := fun a => ((a * (k : ℤ) : ℤ) : ZMod n)
      map_zero' := by simp
      map_add' := by intro a b; simp [add_mul] }
  have hf : f (m : ℤ) = 0 := by
    change (((m : ℤ) * k : ℤ) : ZMod n) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn, Nat.cast_mul]
  let g := ZMod.lift m ⟨f,hf⟩
  have hg : Function.Injective g := by
    apply (ZMod.lift_injective m).mpr
    intro a ha
    change ((a * (k : ℤ) : ℤ) : ZMod n) = 0 at ha
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn, Nat.cast_mul] at ha
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact (mul_dvd_mul_iff_right (show (k : ℤ) ≠ 0 by positivity)).mp ha
  have hr : ∀ x, x ∈ S ↔ ∃ y, g y = x := by
    intro x
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    rw [hS, ← Int.cast_natCast, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd,
      show (n : ℤ) = (m : ℤ) * k by rw [hn, Nat.cast_mul],
      mul_dvd_mul_iff_left (show (m : ℤ) ≠ 0 by positivity)]
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨(t : ZMod m), ?_⟩
      rw [show g (t : ZMod m) = f t from ZMod.lift_coe m ⟨f,hf⟩ t]
      change ((t * k : ℤ) : ZMod n) = _
      rw [mul_comm t]
    · rintro ⟨y,hy⟩
      obtain ⟨t,rfl⟩ := ZMod.intCast_surjective y
      rw [show g (t : ZMod m) = f t from ZMod.lift_coe m ⟨f,hf⟩ t] at hy
      change ((t * k : ℤ) : ZMod n) = (a : ZMod n) at hy
      rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, hn,
        Nat.cast_mul] at hy
      exact (dvd_sub_right (dvd_mul_left (k : ℤ) t)).mp
        (dvd_trans (dvd_mul_left (k : ℤ) (m : ℤ)) hy)
  let u := g.codRestrict S (fun x => (hr _).mpr ⟨x,rfl⟩)
  refine (AddEquiv.ofBijective u ⟨?_,?_⟩).symm
  · intro x y he
    exact hg (congrArg Subtype.val he)
  · intro x
    obtain ⟨y,hy⟩ := (hr x.val).mp x.property
    exact ⟨y,Subtype.ext hy⟩

variable {p : ℕ} [Fact p.Prime] {N X : Type*} [Fintype N] [DecidableEq N]

def pointInvariantFactors [AddCommGroup X] (Γ : Type*) [Group Γ] [DistribMulAction Γ X]
    (E : LayerCoordinates p N X) (n : ℕ) (hn : 0 < n) (h : ℕ)
    (b : Basis N ℤ_[p] (N → ℤ_[p])) (e : N → ℕ) (he : ∀ i, e i ≤ n)
    (hs : integralCoinvariants (LayerCoordinates.representation Γ E).range h =
      Submodule.span ℤ_[p] (Set.range fun i => (p : ℤ_[p]) ^ e i • b i)) :
    pointFixed Γ X p n h ≃+ (∀ i, ZMod (p ^ e i)) := by
  letI : Module ℤ_[p] (ZMod (p^n)) := Module.compHom _ (PadicInt.toZModPow n)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (pointSmithEquiv Γ E n hn h b e hs).trans (AddEquiv.piCongrRight fun i =>
    cyclicKernelEquiv (p ^ e i) (p ^ (n - e i)) (p ^ n) (by positivity) (by positivity)
      (by rw [← pow_add, Nat.add_sub_of_le (he i)]) _ ?_)
  intro x
  change PadicInt.toZModPow n ((p : ℤ_[p]) ^ e i) * x = 0 ↔ _
  rw [map_pow, map_natCast, Nat.cast_pow]

end Q473Plus.Exact
