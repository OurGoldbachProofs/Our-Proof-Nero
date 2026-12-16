import Q484.Height.PureCopies
import Q484.Height.VectorTorsion

namespace Q484.Height
variable {E Γ : Type} [AddCommGroup E] [Group Γ] [DistribMulAction Γ E]
  (N : ℕ) (b : killedBy N E ≃+ ZMod N × ZMod N)

noncomputable section
def pureColumn (g : Γ) : (ZMod N × ZMod N) →+ (ZMod N × ZMod N) where
  toFun v := b (torsionTranslate N g (b.symm v))
  map_zero' := by
    rw [map_zero]
    exact (congrArg b (show torsionTranslate N g (0 : killedBy N E) = 0 from
      Subtype.ext (smul_zero g))).trans (map_zero b)
  map_add' x y := by
    rw [map_add b.symm, ← map_add b]
    apply congrArg b
    exact Subtype.ext (smul_add g _ _)

def pureBlock (g : Γ) : Matrix (Fin 2) (Fin 2) (ZMod N) →+
    Matrix (Fin 2) (Fin 2) (ZMod N) where
  toFun X := Matrix.of fun i j =>
    if i = 0 then (pureColumn N b g (X 0 j, X 1 j)).1 else (pureColumn N b g (X 0 j, X 1 j)).2
  map_zero' := by
    ext i j
    simp [show ((0:ZMod N), (0:ZMod N)) = (0 : ZMod N × ZMod N) from rfl]
  map_add' X Y := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply]
    rw [show (X 0 j + Y 0 j, X 1 j + Y 1 j) = (X 0 j,X 1 j) + (Y 0 j,Y 1 j) from rfl, map_add]
    split <;> rfl

theorem pureBlock_one (X : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    pureBlock N b (1 : Γ) X = X := by
  have h (v : ZMod N × ZMod N) : pureColumn N b (1 : Γ) v = v :=
    (congrArg b (show torsionTranslate N (1 : Γ) (b.symm v) = b.symm v from
      Subtype.ext (one_smul Γ _))).trans (b.apply_symm_apply v)
  ext i j
  fin_cases i <;> simp [pureBlock,h]

theorem pureBlock_mul (g k : Γ) (X : Matrix (Fin 2) (Fin 2) (ZMod N)) :
    pureBlock N b (g*k) X = pureBlock N b g (pureBlock N b k X) := by
  have h (v : ZMod N × ZMod N) :
      pureColumn N b (g*k) v = pureColumn N b g (pureColumn N b k v) := by
    change b (torsionTranslate N (g*k) (b.symm v)) =
      b (torsionTranslate N g (b.symm (b (torsionTranslate N k (b.symm v)))))
    rw [b.symm_apply_apply]
    exact congrArg b (Subtype.ext (mul_smul g k _))
  ext i j
  fin_cases i <;> simp [pureBlock,h]

def pureLinear (g : Γ) : PureCopies (ZMod N) →ₗ[ZMod N] PureCopies (ZMod N) :=
  ((pureBlock N b g).prodMap (pureBlock N b g)).toZModLinearMap N

theorem pureLinear_one (X : PureCopies (ZMod N)) : pureLinear N b (1 : Γ) X = X :=
  Prod.ext (pureBlock_one N b X.1 (Γ := Γ)) (pureBlock_one N b X.2 (Γ := Γ))

theorem pureLinear_mul (g k : Γ) (X : PureCopies (ZMod N)) :
    pureLinear N b (g*k) X = pureLinear N b g (pureLinear N b k X) :=
  Prod.ext (pureBlock_mul N b g k X.1) (pureBlock_mul N b g k X.2)

def pureRepresentation :
    Γ →* (PureCopies (ZMod N) ≃ₗ[ZMod N] PureCopies (ZMod N)) where
  toFun g := {
    toLinearMap := pureLinear N b g
    invFun := pureLinear N b g⁻¹
    left_inv := by intro x; change pureLinear N b g⁻¹ (pureLinear N b g x) = x; rw [← pureLinear_mul, inv_mul_cancel, pureLinear_one]
    right_inv := by intro x; change pureLinear N b g (pureLinear N b g⁻¹ x) = x; rw [← pureLinear_mul, mul_inv_cancel, pureLinear_one] }
  map_one' := LinearEquiv.ext (pureLinear_one N b (Γ := Γ))
  map_mul' g k := LinearEquiv.ext (pureLinear_mul N b g k)

theorem pure_cast_equal [NeZero N] {p : ℕ} (hp : p ∣ N) {x y : ZMod N}
    (h : (N/p) • x = (N/p) • y) :
    ZMod.castHom hp (ZMod p) x = ZMod.castHom hp (ZMod p) y := by
  have he : ((N/p * (x-y).val : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, smul_sub, h, sub_self]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
  have hn : 0 < N/p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hp)
    (Nat.pos_of_dvd_of_pos hp (NeZero.pos N))
  have hd' : N/p * p ∣ N/p * (x-y).val := by rw [Nat.div_mul_cancel hp]; exact hd
  have hdp := Nat.dvd_of_mul_dvd_mul_left hn hd'
  apply sub_eq_zero.mp
  rw [← map_sub]
  have hc := (ZMod.natCast_eq_zero_iff (x-y).val p).mpr hdp
  exact (congrArg (ZMod.castHom hp (ZMod p)) (ZMod.natCast_zmod_val (x-y)).symm).trans
    ((map_natCast _ _).trans hc)

theorem pureBlock_mod [NeZero N] {p : ℕ} (hp : p ∣ N) (g : Γ)
    (fix : ∀ z : killedBy N E, (N/p) • (g • z.val) = (N/p) • z.val)
    (X : Matrix (Fin 2) (Fin 2) (ZMod N)) (i j : Fin 2) :
    ZMod.castHom hp (ZMod p) (pureBlock N b g X i j) = ZMod.castHom hp (ZMod p) (X i j) := by
  have hc (v : ZMod N × ZMod N) : (N/p) • pureColumn N b g v = (N/p) • v := by
    have hz : (N/p) • torsionTranslate N g (b.symm v) = (N/p) • b.symm v :=
      Subtype.ext (fix _)
    change (N/p) • b (torsionTranslate N g (b.symm v)) = (N/p) • v
    simpa only [map_nsmul, b.apply_symm_apply] using congrArg b hz
  apply pure_cast_equal N hp
  have h := hc (X 0 j, X 1 j)
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem pureRepresentation_mod [NeZero N] {p : ℕ} (hp : p ∣ N) (g : Γ)
    (fix : ∀ z : killedBy N E, (N/p) • (g • z.val) = (N/p) • z.val)
    (X : PureCopies (ZMod N)) (i j : Fin 2) :
    ZMod.castHom hp (ZMod p) ((pureRepresentation N b g X).1 i j) =
      ZMod.castHom hp (ZMod p) (X.1 i j) ∧
    ZMod.castHom hp (ZMod p) ((pureRepresentation N b g X).2 i j) =
      ZMod.castHom hp (ZMod p) (X.2 i j) :=
  ⟨pureBlock_mod N b hp g fix X.1 i j, pureBlock_mod N b hp g fix X.2 i j⟩
end
end Q484.Height


