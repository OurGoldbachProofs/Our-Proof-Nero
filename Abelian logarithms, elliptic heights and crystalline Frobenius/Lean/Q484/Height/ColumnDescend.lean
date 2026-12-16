import Q484.Height.ColumnReduction
import Q484.Height.PureRepresentation

namespace Q484.Height
variable {E A I : Type} [AddCommGroup E] [AddCommGroup A] [LinearOrder I]
  {N p : ℕ} [NeZero N] [NeZero p]

private theorem cast_kernel (h : p ∣ N) (x y : ZMod N) :
    ZMod.castHom h (ZMod p) x = ZMod.castHom h (ZMod p) y ↔
    (N/p) • x = (N/p) • y := by
  refine ⟨fun he => ?_, pure_cast_equal N h⟩
  have hz : ((x-y).val : ZMod p) = 0 := by
    rw [← map_natCast (ZMod.castHom h (ZMod p)), ZMod.natCast_zmod_val, map_sub, he, sub_self]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hn : N ∣ N/p * (x-y).val := by
    have hh := Nat.mul_dvd_mul_left (N/p) hd
    rwa [Nat.div_mul_cancel h] at hh
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hn
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, smul_sub] at hh
  exact sub_eq_zero.mp hh

private def coordCast (h : p ∣ N) : TorsionCoords I N →+ TorsionCoords I p where
  toFun x := (fun i => (ZMod.castHom h (ZMod p) (x.1 i).1, ZMod.castHom h (ZMod p) (x.1 i).2),
    fun a => ZMod.castHom h (ZMod p) (x.2 a))
  map_zero' := by ext <;> simp
  map_add' x y := by
    refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (funext fun j => ?_)
    · exact map_add (ZMod.castHom h (ZMod p)) (x.1 i).1 (y.1 i).1
    · exact map_add (ZMod.castHom h (ZMod p)) (x.1 i).2 (y.1 i).2
    · exact map_add (ZMod.castHom h (ZMod p)) (x.2 j) (y.2 j)

private theorem coordCast_eq (h : p ∣ N) (x y : TorsionCoords I N) :
    coordCast h x = coordCast h y ↔ (N/p) • x = (N/p) • y := by
  simp only [coordCast, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.ext_iff, funext_iff,
    Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, cast_kernel h]

theorem column_descend (h : p ∣ N) (j : E →+ A) (hj : Function.Injective j)
    (b : killedBy N E ≃+ TorsionCoords I N)
    (surj : Function.Surjective (columnTorsion h j)) :
    ∃ d : killedBy p A ≃+ TorsionCoords I p, ∀ z, d (columnTorsion h j z) =
      (fun i => (ZMod.castHom h (ZMod p) ((b z).1 i).1, ZMod.castHom h (ZMod p) ((b z).1 i).2),
       fun a => ZMod.castHom h (ZMod p) ((b z).2 a)) := by
  choose s hs using surj
  have eq (x y : killedBy N E) :
      coordCast h (b x) = coordCast h (b y) ↔ columnTorsion h j x = columnTorsion h j y := by
    rw [coordCast_eq, ← map_nsmul, ← map_nsmul, b.injective.eq_iff,
      Subtype.ext_iff, Subtype.ext_iff]
    change (N/p) • x.val = (N/p) • y.val ↔ (N/p) • j x.val = (N/p) • j y.val
    rw [← map_nsmul, ← map_nsmul, hj.eq_iff]
  have add (x y : killedBy p A) :
      coordCast h (b (s (x+y))) = coordCast h (b (s x)) + coordCast h (b (s y)) := by
    rw [← map_add, ← map_add, eq, hs]
    have ha : columnTorsion h j (s x + s y) =
        columnTorsion h j (s x) + columnTorsion h j (s y) := by
      apply Subtype.ext
      change (N/p) • j ((s x).val + (s y).val) = (N/p) • j (s x).val + (N/p) • j (s y).val
      rw [map_add, smul_add]
    rw [ha, hs, hs]
  let d : killedBy p A →+ TorsionCoords I p :=
    { toFun := fun x => coordCast h (b (s x))
      map_add' := add
      map_zero' := by
        have hz := add 0 0
        rw [zero_add] at hz
        exact (add_left_cancel ((add_zero _).trans hz)).symm }
  have hd (z : killedBy N E) : d (columnTorsion h j z) = coordCast h (b z) :=
    (eq _ _).mpr (hs _)
  have inj : Function.Injective d := by
    intro x y hxy
    exact (hs x).symm.trans (((eq (s x) (s y)).mp hxy).trans (hs y))
  have onto : Function.Surjective d := by
    intro t
    let lift := fun a : ZMod p => (a.val : ZMod N)
    let y : TorsionCoords I N := (fun i => (lift (t.1 i).1, lift (t.1 i).2), fun a => lift (t.2 a))
    refine ⟨columnTorsion h j (b.symm y), ?_⟩
    rw [hd,b.apply_symm_apply]
    have hl (a : ZMod p) : ZMod.castHom h (ZMod p) (lift a) = a := by
      unfold lift
      rw [map_natCast, ZMod.natCast_zmod_val]
    exact Prod.ext (funext fun i => Prod.ext (hl (t.1 i).1) (hl (t.1 i).2))
      (funext fun j => hl (t.2 j))
  exact ⟨AddEquiv.ofBijective d ⟨inj,onto⟩, hd⟩

end Q484.Height


