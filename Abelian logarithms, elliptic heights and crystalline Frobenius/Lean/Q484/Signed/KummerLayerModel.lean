import Q484.Signed.KummerFiniteLayers

namespace Q484.Signed
noncomputable section
open scoped Classical

variable (p : ℕ) {D : Type*} [Group D] (tower : ℕ → Subgroup D) (L : Type*) [AddCommGroup L] [DistribMulAction D L]
  [TopologicalSpace D] [TopologicalSpace L] [IsTopologicalAddGroup L]

def kummerLayerZ (n : ℕ) : AddSubgroup (↥(tower n) → L) where
  carrier := {c | (∀ g, p^n • c g = 0) ∧ (∀ g h, c (g*h) = c g + (g : D) • c h) ∧ Continuous c}
  zero_mem' := ⟨by simp, by simp, continuous_const⟩
  add_mem' := by
    rintro c d ⟨hc,ec,cc⟩ ⟨hd,ed,cd⟩
    refine ⟨?_,?_,cc.add cd⟩
    · intro g
      simp [smul_add,hc,hd]
    · intro g h
      simp only [Pi.add_apply,ec,ed,smul_add]
      abel
  neg_mem' := by
    rintro c ⟨hc,ec,cc⟩
    refine ⟨?_,?_,cc.neg⟩
    · intro g
      simp [hc]
    · intro g h
      simp only [Pi.neg_apply,ec,smul_neg]
      abel

def kummerLayerB (n : ℕ) : AddSubgroup (kummerLayerZ p tower L n) where
  carrier := {c | ∃ y : L, p^n • y = 0 ∧ ∀ g, c.val g = (g : D) • y - y}
  zero_mem' := ⟨0, by simp, fun g => by simp⟩
  add_mem' := by
    rintro c d ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    refine ⟨x+y, by rw [smul_add,hx,hy,add_zero], fun g => ?_⟩
    change c.val g + d.val g = _
    rw [ex,ey,smul_add]
    abel
  neg_mem' := by
    rintro c ⟨x,hx,ex⟩
    refine ⟨-x, by rw [smul_neg,hx,neg_zero], fun g => ?_⟩
    change -c.val g = _
    rw [ex,smul_neg]
    abel

abbrev kummerLayer (n : ℕ) := ↥(kummerLayerZ p tower L n) ⧸ kummerLayerB p tower L n

omit [TopologicalSpace L] [IsTopologicalAddGroup L] in
private theorem raiseTorsion {n m : ℕ} (h : n ≤ m) {x : L} (hx : p^n • x = 0) :
    p^m • x = 0 := by
  obtain ⟨k,hk⟩ := pow_dvd_pow p h
  rw [hk,mul_comm,mul_smul,hx,smul_zero]

variable (hd : Antitone tower)

def kummerLayerIncl (n m : ℕ) (h : n ≤ m) :
    kummerLayerZ p tower L n →+ kummerLayerZ p tower L m where
  toFun c := ⟨fun g => c.val ⟨g.val,hd h g.property⟩,
    fun g => raiseTorsion p L h (c.property.1 ⟨g.val,hd h g.property⟩),
    fun g k => c.property.2.1 ⟨g.val,hd h g.property⟩ ⟨k.val,hd h k.property⟩,
    c.property.2.2.comp (continuous_subtype_val.subtype_mk (fun g => hd h g.property))⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def kummerLayerUp (n m : ℕ) (h : n ≤ m) :
    kummerLayer p tower L n →+ kummerLayer p tower L m :=
  QuotientAddGroup.map _ _ (kummerLayerIncl p tower L hd n m h) (by
    rintro c ⟨y,hy,he⟩
    exact ⟨y,raiseTorsion p L h hy,fun g => he ⟨g.val,hd h g.property⟩⟩)

instance kummerLayerSystem :
    DirectedSystem (kummerLayer p tower L) (kummerLayerUp p tower L hd · · ·) where
  map_self := by
    intro n x
    induction x using QuotientAddGroup.induction_on with
    | _ c => rfl
  map_map := by
    intro k j i hij hjk x
    induction x using QuotientAddGroup.induction_on with
    | _ c => rfl

def kummerLayerRepr (n : ℕ) (c : D → L) : kummerLayer p tower L n :=
  if h : (fun g : tower n => c (g : D)) ∈ kummerLayerZ p tower L n then
    QuotientAddGroup.mk (⟨_,h⟩ : kummerLayerZ p tower L n) else 0

theorem kummerLayerZero : kummerLayerRepr p tower L 0 0 = 0 := by
  unfold kummerLayerRepr
  split
  · rfl
  · rfl

variable [ContinuousSMul D L]

theorem kummerLayerStep (n : ℕ) (c : D → L) (hc : ∀ g, p^(n+1) • c g = 0)
    (he : ∀ g h, c (g*h) = c g + g • c h) (hb : ∃ y : L, ∀ g, c g = g • y - y) :
    p • kummerLayerRepr p tower L (n+1) c = kummerLayerUp p tower L hd n (n+1) (Nat.le_succ n)
      (kummerLayerRepr p tower L n (fun g => p • c g)) := by
  have cont : Continuous c := by
    obtain ⟨y,hy⟩ := hb
    rw [funext hy]
    exact (continuous_id.smul continuous_const).sub continuous_const
  have h : (fun g : tower (n+1) => c (g : D)) ∈ kummerLayerZ p tower L (n+1) :=
    ⟨fun g => hc g.val,fun g k => he g.val k.val,cont.comp continuous_subtype_val⟩
  have hpc : (fun g : tower n => p • c (g : D)) ∈ kummerLayerZ p tower L n := by
    refine ⟨?_,?_,(cont.comp continuous_subtype_val).const_smul p⟩
    · intro g
      rw [← mul_smul,← pow_succ,hc]
    · intro g k
      change p • c (g.val * k.val) = _
      rw [he,smul_add,smul_comm p g.val]
  rw [kummerLayerRepr,dite_eq_left h,kummerLayerRepr,dite_eq_left hpc]
  change p • (QuotientAddGroup.mk' (kummerLayerB p tower L (n+1))) ⟨_,h⟩ = _
  rw [← map_nsmul]
  rfl

variable {L} {P : Type*} [AddCommGroup P] (point : P →+ L)
    (fixed : ∀ (x : P) (g : D), g • point x = point x)
    (divide : ∀ n : ℕ, ∀ x, ∃ y : L, p ^ n • y = point x)

private def layerDelta (n : ℕ) (x : P) (y : L) (hy : p^n • y = point x)
    (hf : ∀ (x : P) (g : D), g • point x = point x) : kummerLayerZ p tower L n :=
  ⟨fun g => (g : D) • y - y, fun g => by rw [smul_sub,smul_comm (p^n) g.val,hy,hf,sub_self],
    fun g h => by
      change (g.val * h.val) • y - y = (g.val • y - y) + g.val • (h.val • y - y)
      rw [mul_smul,smul_sub]
      abel,
    (continuous_subtype_val.smul continuous_const).sub continuous_const⟩

include fixed in
private theorem layerDelta_eq (n : ℕ) (x : P) (y z : L)
    (hy : p^n • y = point x) (hz : p^n • z = point x) :
    (QuotientAddGroup.mk (layerDelta p tower point n x y hy fixed) : kummerLayer p tower L n) =
      QuotientAddGroup.mk (layerDelta p tower point n x z hz fixed) := by
  apply sub_eq_zero.mp
  change QuotientAddGroup.mk (layerDelta p tower point n x y hy fixed -
    layerDelta p tower point n x z hz fixed) = (0 : kummerLayer p tower L n)
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine ⟨y-z, by rw [smul_sub,hy,hz,sub_self], fun g => ?_⟩
  change (g.val • y - y) - (g.val • z - z) = _
  rw [smul_sub]
  abel

def kummerLayerRes (n : ℕ) : P →+ kummerLayer p tower L n where
  toFun x := QuotientAddGroup.mk (layerDelta p tower point n x (divide n x).choose
    (divide n x).choose_spec fixed)
  map_zero' := by
    have h := layerDelta_eq p tower point fixed n 0 _ 0 (divide n 0).choose_spec
      (by rw [smul_zero,map_zero])
    refine h.trans ?_
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    exact ⟨0,smul_zero _,fun _ => rfl⟩
  map_add' := by
    intro x y
    have he : p^n • ((divide n x).choose + (divide n y).choose) = point (x+y) := by
      rw [smul_add,(divide n x).choose_spec,(divide n y).choose_spec,map_add]
    refine (layerDelta_eq p tower point fixed n (x+y) _ _ (divide n (x+y)).choose_spec he).trans ?_
    refine congrArg (QuotientAddGroup.mk' (kummerLayerB p tower L n))
      (show layerDelta p tower point n (x+y) _ he fixed =
        layerDelta p tower point n x _ (divide n x).choose_spec fixed +
        layerDelta p tower point n y _ (divide n y).choose_spec fixed from ?_)
    apply Subtype.ext
    funext g
    change g.val • ((divide n x).choose + (divide n y).choose) - _ =
      (g.val • (divide n x).choose - _) + (g.val • (divide n y).choose - _)
    rw [smul_add]
    abel

theorem kummerLayerRep (n : ℕ) (x : P) (y : L) (hy : p^n • y = point x) :
    kummerLayerRes p tower point fixed divide n x = kummerLayerRepr p tower L n (fun g => g • y - y) := by
  have hv : (fun g : tower n => g.val • y - y) ∈ kummerLayerZ p tower L n :=
    (layerDelta p tower point n x y hy fixed).property
  rw [kummerLayerRepr,dite_eq_left hv]
  exact layerDelta_eq p tower point fixed n x _ y (divide n x).choose_spec hy

end
end Q484.Signed
