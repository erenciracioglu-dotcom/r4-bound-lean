module

public import FourTermBound.DVBox
public import FourTermBound.DVStatement

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000


abbrev interval (N : ℕ) (h : 0 < N) : Box := ⟨1, fun _ => N, fun _ => h⟩

lemma interval_card {N : ℕ} (h : 0 < N) : (interval N h).sites.card = N := by
  rw [Box.card]
  simp [interval]

def onInterval (S : Finset ℕ) (x : Pt 1) : ℝ :=
  if (x 0 + 1).toNat ∈ S then 1 else 0

lemma interval_mem {N : ℕ} (h : 0 < N) (x : Pt 1) :
    x ∈ (interval N h).sites ↔ 0 ≤ x 0 ∧ x 0 < N := by
  rw [Box.mem]
  change (∀ i : Fin 1, 0 ≤ x i ∧ x i < N) ↔ _
  exact ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

lemma interval_sum {N : ℕ} (h : 0 < N) {S : Finset ℕ} (hS : S ⊆ Icc 1 N) :
    ∑ x ∈ (interval N h).sites, onInterval S x = (S.card : ℝ) := by
  unfold onInterval
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  apply congrArg Nat.cast
  apply Finset.card_bij (fun (x : Pt 1) _ => (x 0 + 1).toNat)
  · intro x hx
    exact (mem_filter.mp hx).2
  · intro x hx y hy he
    have a := (interval_mem h x).mp (mem_filter.mp hx).1
    have b := (interval_mem h y).mp (mem_filter.mp hy).1
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    omega
  · intro i hi
    have a := mem_Icc.mp (hS hi)
    let x : Pt 1 := fun _ => (i : ℤ) - 1
    have he : (x 0 + 1).toNat = i := by simp [x]
    refine ⟨x, mem_filter.mpr ⟨(interval_mem h x).mpr ?_, he.symm ▸ hi⟩, he⟩
    dsimp [x]
    omega

lemma interval_sparse {N : ℕ} (h : 0 < N) {S : Finset ℕ} (hf : APFree 4 S) :
    Sparse (interval N h) (onInterval S) := by
  constructor
  · intro x _
    unfold onInterval
    split <;> simp
  · change ∀ x v : Pt 1, v ≠ 0 → _
    intro x v hv ha
    have g (i : ℕ) (hi : i < 4) :
        0 ≤ x 0 + i * v 0 ∧ (x 0 + i * v 0 + 1).toNat ∈ S := by
      obtain ⟨u,p⟩ := ha i hi
      have hh := ((interval_mem h _).mp u).1
      change 0 < onInterval S (x + i • v) at p
      change 0 ≤ (x + i • v) 0 at hh
      simp only [onInterval, Pi.add_apply, nsmul_eq_mul] at hh p
      split at p
      · exact ⟨hh, by assumption⟩
      · exact (lt_irrefl _ p).elim
    have ne : v 0 ≠ 0 := by
      intro hz
      apply hv
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact hz
    have z := g 0 (by decide)
    have t := g 3 (by decide)
    rcases lt_or_gt_of_ne ne with hn | hp
    · apply hf (x 0 + 3 * v 0 + 1).toNat (-v 0).toNat (by omega)
      intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have e : (x 0 + 3 * v 0 + 1).toNat + i * (-v 0).toNat =
          (x 0 + (↑(3 - i : ℕ) : ℤ) * v 0 + 1).toNat := by
        rcases hi' with rfl | rfl | rfl | rfl <;> norm_num at * <;> omega
      rw [e]
      exact (g _ (by omega)).2
    · apply hf (x 0 + 1).toNat (v 0).toNat (by omega)
      intro i hi
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      have e : (x 0 + 1).toNat + i * (v 0).toNat =
          (x 0 + (i : ℤ) * v 0 + 1).toNat := by
        rcases hi' with rfl | rfl | rfl | rfl <;> norm_num at * <;> omega
      rw [e]
      exact (g i hi).2

lemma noTests {n : ℕ} (C : Fin 0 → Quad n) (x : Pt n) (w : ℝ) : Near C x w :=
  fun i => Fin.elim0 i

lemma interval_score {N : ℕ} (h : 0 < N) {S : Finset ℕ} (hS : S ⊆ Icc 1 N)
    {g w v : ℝ} (hg : (N : ℝ) * g < S.card) :
    Score (interval N h) (onInterval S) (d:=0) Fin.elim0 w v g := by
  simp only [Score, reward, ite_eq_left (noTests _ _ _), sum_sub_distrib, sum_const,
    nsmul_eq_mul, interval_sum h hS]
  apply sub_pos.mpr
  exact lt_of_eq_of_lt (congrArg (fun n : ℕ => (n:ℝ)*g) (interval_card h)) hg

end FourTerm
