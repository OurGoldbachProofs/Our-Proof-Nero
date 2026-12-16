import Q484.MixedFull.Character
import Q484.MixedFull.Reindex

namespace Q484.Mixed
open Q484.Readout Q484.Smooth Q484.Main Matrix
variable {F : Type} [Field F] {N : ℕ} [NeZero N] {d : ℕ} {α β : Type}
local notation "G" => Multiplicative (Fin d → ZMod N)

def divisionQ (_r : α × β) (x : G) : Fin d → ZMod N := x.toAdd

theorem divisionQ_bijective (r : α × β) :
    Function.Bijective (divisionQ (N := N) (d := d) r) :=
  Multiplicative.toAdd.bijective

theorem divisionQ_mul (r : α × β) (x y : G) :
    divisionQ r (x*y) = divisionQ r x + divisionQ r y := rfl

theorem divisionFrequencies (σ : F →+* ℂ) (ζ : F)
    (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    (χ : G → G →* Fˣ)
    (hχ : ∀ a y, (χ a y : F) = ζ ^ (dotProduct a.toAdd y.toAdd).val)
    (τ : F →+* ℂ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ) :
    ∃ κ : (ZMod N)ˣ, τ ζ = ZMod.stdAddChar κ.val ∧
      ∀ r : α × β, let q' := globalFrequencies κ (↑g⁻¹) divisionQ r
      Function.Bijective q' ∧
      (∀ a j, ∑ i, q' a i * g.val i j = κ.val * divisionQ r a j) ∧
      ∀ a y, τ (χ a y : F) =
        ZMod.stdAddChar (dotProduct (q' a) (g.val *ᵥ y.toAdd)) := by
  obtain ⟨κ,hκ,_⟩ := shiftStandardUnit σ ζ hroot (divisionRoot_exp σ ζ hζ) τ
  refine ⟨κ,hκ,?_⟩
  intro r q'
  refine ⟨globalFrequencies_bijective κ g.val (↑g⁻¹) divisionQ (Units.inv_mul g) r
    (divisionQ_bijective r), globalFrequencies_mul κ g.val (↑g⁻¹) divisionQ (Units.inv_mul g) r, ?_⟩
  intro a y
  have hp (n : ℕ) : ZMod.stdAddChar κ.val ^ n = ZMod.stdAddChar (κ.val * (n : ZMod N)) := by
    induction n with
    | zero => simp [AddChar.map_zero_eq_one]
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, AddChar.map_add_eq_mul]
  rw [hχ, map_pow, hκ, hp, ZMod.natCast_zmod_val]
  have hvec : q' a ᵥ* g.val = κ.val • a.toAdd := by
    funext j
    exact globalFrequencies_mul κ g.val (↑g⁻¹) divisionQ (Units.inv_mul g) r a j
  rw [dotProduct_mulVec, hvec, smul_dotProduct, smul_eq_mul]

theorem reindexUnit_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (e : Fin d ≃ Letter ι) (A : (Letter ι → ZMod N) ≃ₗ[ZMod N] (Letter ι → ZMod N))
    (v : Letter ι → ZMod N) :
    (reindexUnit e A).val *ᵥ (v ∘ e) = A v ∘ e := by
  let M := LinearMap.toMatrix' A.toLinearMap
  have h : M.mulVec v = A v := by
    unfold M
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  rw [← h]
  funext i
  exact Fintype.sum_equiv e (fun j => M (e i) (e j) * v (e j))
    (fun j => M (e i) j * v j) (fun _ => rfl)

end Q484.Mixed
