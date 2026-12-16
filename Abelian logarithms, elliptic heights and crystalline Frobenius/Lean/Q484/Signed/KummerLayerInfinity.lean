import Q484.Signed.KummerLayerModel
import Q484.Signed.KummerActual

namespace Q484.Signed
noncomputable section

private theorem layerLift {U : ℕ → Type*} [∀ n, AddCommGroup (U n)]
    {H : Type*} [AddCommGroup H] (up : ∀ n m, n ≤ m → U n →+ U m)
    [DirectedSystem U (up · · ·)] (f : ∀ n, U n →+ H)
    (hf : ∀ n m h x, f m (up n m h x) = f n x) :
    ∃ F : DirectLimit U up →+ H, ∀ n x, F (tateInc up n x) = f n x := by
  choose level rep hr using tateInc_cover up
  let value (x : DirectLimit U up) := f (level x) (rep x)
  have ev (n : ℕ) (x : U n) : value (tateInc up n x) = f n x := by
    obtain ⟨k,ha,hb,he⟩ := tateInc_eventual up _ n _ x (hr (tateInc up n x))
    have eq := congrArg (f k) he
    rw [hf,hf] at eq
    exact eq
  refine ⟨{ toFun := value, map_zero' := ?_, map_add' := ?_ }, ev⟩
  · rw [← map_zero (tateInc up 0),ev,map_zero]
  · intro x y
    obtain ⟨n,u,rfl⟩ := tateInc_cover up x
    obtain ⟨m,v,rfl⟩ := tateInc_cover up y
    rw [← tateInc_coherent up n (max n m) (le_max_left _ _) u,
      ← tateInc_coherent up m (max n m) (le_max_right _ _) v,
      ← map_add,ev,ev,ev,map_add]

variable (p : ℕ) {D : Type*} [Group D] (tower : ℕ → Subgroup D)
    (L : Type*) [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace D] [TopologicalSpace L] [IsTopologicalAddGroup L]

abbrev kummerInfinityGroup := ↥(⨅ n, tower n : Subgroup D)

abbrev kummerInfinityClasses :=
  letI := galoisPrimaryAction p L D
  (kummerInfinityGroup tower → ↥(galoisPrimary p L)) ⧸
    (signedCoboundary (kummerInfinityGroup tower) (galoisPrimary p L)).range

def kummerInfinityCochain (n : ℕ) :
    kummerLayerZ p tower L n →+ (kummerInfinityGroup tower → ↥(galoisPrimary p L)) where
  toFun c g := ⟨c.val ⟨g.val, (iInf_le tower n : (⨅ i, tower i) ≤ tower n) g.property⟩,
    n,c.property.1 ⟨g.val, (iInf_le tower n : (⨅ i, tower i) ≤ tower n) g.property⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def kummerInfinityRes (n : ℕ) : kummerLayer p tower L n →+ kummerInfinityClasses p tower L := by
  letI := galoisPrimaryAction p L D
  refine QuotientAddGroup.map _ _ (kummerInfinityCochain p tower L n) ?_
  rintro c ⟨y,hy,he⟩
  refine ⟨⟨y,n,hy⟩,?_⟩
  funext g
  exact Subtype.ext (he ⟨g.val,(iInf_le tower n : (⨅ i, tower i) ≤ tower n) g.property⟩).symm

variable (hd : Antitone tower)

theorem kummerInfinityRes_up (n m : ℕ) (h : n ≤ m) (x : kummerLayer p tower L n) :
    kummerInfinityRes p tower L m (kummerLayerUp p tower L hd n m h x) =
      kummerInfinityRes p tower L n x := by
  induction x using QuotientAddGroup.induction_on with
  | _ c => rfl

def kummerLayerInfinity :
    DirectLimit (kummerLayer p tower L) (kummerLayerUp p tower L hd) →+
      kummerInfinityClasses p tower L :=
  (layerLift (kummerLayerUp p tower L hd) (kummerInfinityRes p tower L)
    (kummerInfinityRes_up p tower L hd)).choose

theorem kummerLayerInfinity_inc (n : ℕ) (x : kummerLayer p tower L n) :
    kummerLayerInfinity p tower L hd (tateInc (kummerLayerUp p tower L hd) n x) =
      kummerInfinityRes p tower L n x :=
  (layerLift (kummerLayerUp p tower L hd) (kummerInfinityRes p tower L)
    (kummerInfinityRes_up p tower L hd)).choose_spec n x

theorem kummerLayerInfinity_mk (n : ℕ) (c : kummerLayerZ p tower L n) :
    kummerLayerInfinity p tower L hd (tateInc (kummerLayerUp p tower L hd) n
      (QuotientAddGroup.mk c)) = QuotientAddGroup.mk (kummerInfinityCochain p tower L n c) := by
  exact kummerLayerInfinity_inc p tower L hd n (QuotientAddGroup.mk c)

theorem kummerLayerInfinity_repr (n : ℕ) (c : D → L)
    (hc : (fun g : tower n => c g.val) ∈ kummerLayerZ p tower L n)
    (d : kummerInfinityGroup tower → ↥(galoisPrimary p L))
    (he : ∀ g, (d g).val = c g.val) :
    kummerLayerInfinity p tower L hd (tateInc (kummerLayerUp p tower L hd) n
      (kummerLayerRepr p tower L n c)) = QuotientAddGroup.mk d := by
  rw [kummerLayerRepr,dif_pos hc,kummerLayerInfinity_mk]
  have eq : kummerInfinityCochain p tower L n ⟨_,hc⟩ = d :=
    funext fun g => Subtype.ext (he g).symm
  rw [eq]

end
end Q484.Signed
