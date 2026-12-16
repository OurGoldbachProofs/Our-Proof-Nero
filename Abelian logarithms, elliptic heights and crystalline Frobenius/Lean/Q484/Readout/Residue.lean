import Q484.Readout.Shear

namespace Q484.Readout

variable {N ℓ : ℕ} [Fact ℓ.Prime] {ι : Type*}

/-- Lines 1307–1317. In finiteShearRows the vector S i labels column i. -/
def residueRow (hd : ℓ ∣ N) (x : ℕ) (w : ι → ZMod N) (S : ι → ι → ZMod N) :
    Unit ⊕ ι ⊕ (ι × ι) → ZMod ℓ :=
  blockCoordinates ((x : ZMod ℓ), (fun i => ZMod.castHom hd (ZMod ℓ) (w i)),
    fun ij => ZMod.castHom hd (ZMod ℓ) (S ij.2 ij.1))

theorem residueRow_shear (hd : ℓ ∣ N) {v : ι → ZMod N} {u : ι → ZMod ℓ}
    (red : (fun i => ZMod.castHom hd (ZMod ℓ) (v i)) = u)
    (x : ℕ) (w : ι → ZMod N) (S : ι → ι → ZMod N) :
    residueRow hd x (w + x • v) S = coordinateShear u (residueRow hd x w S) := by
  have shift : (fun i => ZMod.castHom hd (ZMod ℓ) ((w + x • v) i)) =
      (fun i => ZMod.castHom hd (ZMod ℓ) (w i)) + (x : ZMod ℓ) • u := by
    funext i
    change ZMod.castHom hd (ZMod ℓ) (w i + x • v i) =
      ZMod.castHom hd (ZMod ℓ) (w i) + (x : ZMod ℓ) * u i
    rw [map_add, map_nsmul, nsmul_eq_mul, ← red]
  unfold residueRow
  rw [coordinateShear_apply, shift]

end Q484.Readout
