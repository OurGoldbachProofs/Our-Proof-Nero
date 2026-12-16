import Q484.Criterion.MapRegisters
import Q484.Criterion.ColumnRange
import Q484.Criterion.ColumnSplit
namespace Q484.Criterion
open Q484.Stopping Q484.Upper Q484.Compression
open scoped Classical
set_option maxHeartbeats 2000000

theorem orbitRegisters {κ : Type} [Fintype κ] [DecidableEq κ] {N w : ℕ} [NeZero N]
    (V : Submodule ℚ (κ → ℚ)) (B : Module.Basis (Fin w) ℤ (rationalLattice V)) :
    ∃ A : Matrix κ (Fin w) ℤ, ∃ D : Matrix (Fin w) κ ℤ,
      (∀ i j, A i j = (B j).val i) ∧ D * A = 1 ∧
      Function.LeftInverse (ColumnMap N D) (ColumnMap N A) ∧
      ∀ (S : AddSubgroup (κ → ZMod N)) (g : (κ → ZMod N) ≃+ (κ → ZMod N)) (m b : ℕ),
      S.index = m →
      FrequencyBudget (S.map g.toAddMonoidHom)
        ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) b →
      let U := S.map g.toAddMonoidHom
      let f := ColumnMap N A
      let r := ColumnMap N D
      let T := (U ⊓ f.range).comap U.subtype
      let d := (U ⊔ f.range).index
      U.index = m ∧ FrequencyBudget U f.range b ∧ b ≤ d ∧
      m * Nat.card (U.comap f) = d * N ^ Fintype.card (Fin w) ∧
      Nat.card (U ⧸ T) * (d * N ^ w) = N ^ Fintype.card κ ∧
      ∃ e : S ≃ (U ⧸ T) × (U.comap f), ∀ x : S,
        r (g x.val) = r (cosetRep T (e x).1).val + (e x).2.val := by
  obtain ⟨A,D,hA,hD,hspan⟩ := columnSplit V B
  have hs := columnMap_split N A D hD
  refine ⟨A,D,hA,hD,hs,?_⟩
  intro S g m b hm hb U f r T d
  have hi : U.index = m := (registerIndex S g).trans hm
  have hbudget : FrequencyBudget U f.range b := by
    unfold f
    rw [columnMap_range N A _ hspan]
    exact hb
  obtain ⟨hd,hfreq,hvol,e,he⟩ := frequencyRegisters U f r hs hi hbudget
  refine ⟨hi,hbudget,hd,hfreq,?_,(registerRelabel S g).trans e,fun x => he (registerRelabel S g x)⟩
  exact hvol.trans (by rw [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card])

end Q484.Criterion
