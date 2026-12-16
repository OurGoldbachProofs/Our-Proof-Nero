import Q484.Height.ColumnGalois

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper
variable {I G D : Type} [Group G] [LinearOrder I] [AddCommGroup D] [DistribMulAction G D]
  {N p : ℕ} [Fact p.Prime] [NeZero N]

private theorem label_cast (h : p ∣ N) (x y : ZMod N)
    (he : ZMod.castHom h (ZMod p) x = ZMod.castHom h (ZMod p) y) :
    (N/p) • x = (N/p) • y := by
  have hz : (((x-y).val : ℕ) : ZMod p) = 0 := by
    rw [← map_natCast (ZMod.castHom h (ZMod p)),ZMod.natCast_zmod_val,map_sub,he,sub_self]
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
  apply sub_eq_zero.mp
  rw [← smul_sub,← ZMod.natCast_zmod_val (x-y),hk,nsmul_eq_mul,← Nat.cast_mul,
    ← mul_assoc,Nat.div_mul_cancel h,Nat.cast_mul,ZMod.natCast_self,zero_mul]

private theorem label_divide (h : p ∣ N) (x : ZMod N) (hx : p • x = 0) :
    ∃ y : ZMod N, (N/p) • y = x := by
  have hz : ((p * x.val : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← nsmul_eq_mul,hx]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hd' : p * (N/p) ∣ p * x.val := by rw [Nat.mul_div_cancel' h]; exact hd
  obtain ⟨k,hk⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos p) hd'
  refine ⟨k,?_⟩
  rw [nsmul_eq_mul,← Nat.cast_mul,← hk,ZMod.natCast_zmod_val]

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

theorem label_fixed (h : p ∣ N)
    (ρ : G →* (MOneCoords I (ZMod N) ≃ₗ[ZMod N] MOneCoords I (ZMod N)))
    (β : killedBy N D ≃+ ZMod N × ZMod N) (g : G)
    (fix : ∀ x, (columnSplit I p (reduceRepresentation h
      (columnProduct ρ (pureRepresentation N β)) g x)).2 = (columnSplit I p x).2)
    (z : killedBy p D) : g • z.val = z.val := by
  have hf (w : killedBy N D) : (N/p) • (g • w.val) = (N/p) • w.val := by
    let S : Matrix (Fin 2) (Fin 2) (ZMod N) :=
      Matrix.of fun i _ => if i = 0 then (β w).1 else (β w).2
    let x := (columnSplit I N).symm (0,S,0)
    let σ := columnProduct ρ (pureRepresentation N β)
    have he : reduceRepresentation h σ g (residueMap _ h x) = residueMap _ h (σ g x) :=
      reduceAut_apply h (σ g) x
    have hs := fix (residueMap _ h x)
    rw [he] at hs
    have hr : (columnSplit I N (σ g x)).2 = pureRepresentation N β g (S,0) := by
      rw [show σ = columnProduct ρ (pureRepresentation N β) from rfl,columnProduct_split]
      simp [x]
    have ht (i : Fin 2) : (N/p) • pureBlock N β g S i 0 = (N/p) • S i 0 := by
      apply label_cast h
      have hv := congrArg (fun Y : PureCopies (ZMod p) => Y.1 i 0) hs
      change ZMod.castHom h (ZMod p) ((columnSplit I N (σ g x)).2.1 i 0) =
        ZMod.castHom h (ZMod p) ((columnSplit I N x).2.1 i 0) at hv
      rw [hr,show columnSplit I N x = (0,S,0) from LinearEquiv.apply_symm_apply _ _] at hv
      exact hv
    have eq : (N/p) • Q484.Height.pureColumn N β g (β w) = (N/p) • β w :=
      Prod.ext (ht 0) (ht 1)
    change (N/p) • β (torsionTranslate N g (β.symm (β w))) = _ at eq
    rw [β.symm_apply_apply,← map_nsmul,← map_nsmul] at eq
    exact congrArg Subtype.val (β.injective eq)
  let v : killedBy N D := ⟨z.val,by
    change N • z.val = 0
    rw [← Nat.div_mul_cancel h,mul_smul,show p • z.val = 0 from z.property,smul_zero]⟩
  have hv : p • β v = 0 := by
    rw [← map_nsmul,show p • v = 0 from Subtype.ext z.property,map_zero]
  obtain ⟨a,ha⟩ := label_divide h (β v).1 (congrArg Prod.fst hv)
  obtain ⟨b,hb⟩ := label_divide h (β v).2 (congrArg Prod.snd hv)
  have hw : (N/p) • β.symm (a,b) = v := by
    apply β.injective
    rw [map_nsmul,β.apply_symm_apply]
    exact Prod.ext ha hb
  have e := hf (β.symm (a,b))
  rw [smul_comm (N/p) g, show (N/p) • (β.symm (a,b)).val = z.val from congrArg Subtype.val hw] at e
  exact e

end Q484.Height
