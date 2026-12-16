import Q484.Spectral.OrdinarySystem
import Q484.Spectral.PlaneNonnegative

namespace Q484.Spectral
open Real
open scoped Classical

theorem OrdinarySystem.bounds {S : Type} [Fintype S] (P : OrdinarySystem S)
    (site : S) (d : S → Type) [∀ i, Fintype (d i)] (T : (∀ i, d i) → ℂ)
    (hn : T ≠ 0) (a : ℝ) (ha : 0 < a) :
    a * (log (P.value d T) / log 2) ≤ a * (log (Fintype.card (∀ i, d i)) / log 2) := by
  have h1 := ordinary_one_le T hn (P.value d) (P.value (fun _ => Unit))
    (P.mono _ _) P.unit
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply Real.log_le_log (zero_lt_one.trans_le h1)
  exact spectrum_card_bound site T (P.value d)
    (P.value (fun i => (∀ j, d j) × d i)) (P.value (fun _ => Unit))
    (P.mono _ _) (P.add d _) (P.mono _ _) (P.unit 1 one_ne_zero)

noncomputable def systemValue {s : ℕ} {Ω : Type} (G : Ω → OrdinarySystem (ChainSites s))
    (d t : ℕ) (ω : Ω) : SiteTensor s d t → ℝ := (G ω).value (siteBasis s d t)

noncomputable section
local instance (priority := high) chainSystemDecEq (s : ℕ) : DecidableEq (ChainSites s) :=
  Classical.typeDecidableEq _

theorem systemBounds {s d t : ℕ} {Ω : Type} [Nonempty Ω]
    (G : Ω → OrdinarySystem (ChainSites s)) (hd : 0 < d) (a : ℝ) (ha : 0 < a) :
    BddAbove (Set.range fun ω => a *
      (log (systemValue G d t ω (grouped s d t (identityPower s d t))) / log 2)) ∧
    0 ≤ planeValue (systemValue G d t) a (identityPower s d t) ∧
    planeValue (systemValue G d t) a (identityPower s d t) ≤
      a * (t * (3 * (s : ℝ) + 2 * (log d / log 2))) := by
  have hn := groupedIdentityNonzero (s := s) (t := t) hd
  have upper (ω : Ω) := (G ω).bounds (.inl 0) (siteBasis s d t) _ hn a ha
  have bounded : BddAbove (Set.range fun ω => a *
      (log (systemValue G d t ω (grouped s d t (identityPower s d t))) / log 2)) :=
    ⟨_, by rintro _ ⟨ω, rfl⟩; exact upper ω⟩
  refine ⟨bounded, ?_, ?_⟩
  · exact supremum_nonneg _ hn (systemValue G d t) (fun ω => (G ω).value (fun _ => Unit))
      (fun ω => (G ω).mono _ _) (fun ω => (G ω).unit) a ha.le bounded
  · rw [← log_chainEntries s d t hd, Fintype.card_congr (groupLegs s d t)]
    exact ciSup_le upper

end
end Q484.Spectral
