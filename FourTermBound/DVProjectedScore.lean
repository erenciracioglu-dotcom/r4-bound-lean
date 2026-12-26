module

public import FourTermBound.DVProjectedData

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable (F : Test d k) (H : AddSubgroup (Vec k)) (s : Finset β)
  (a : β → ℝ) (X : β → Vec d) (Z : β → Vec k)
def shiftedScore (v : H) := avg s fun i => effect F a X Z i v

variable {s a}

lemma averaged (ha : ∀ i ∈ s, |a i| ≤ 1) :
    mean (shiftedScore F H s a X Z) =
      avg s fun i => a i * (projected F H).F (X i) (Z i) := by
  unfold shiftedScore
  rw [mean_avg (f:=fun i (v : H) => effect F a X Z i v)
    (fun i hi => ⟨1,fun v => effect_cap ha F X Z i hi v⟩)]
  apply avg.congr
  intro i _
  exact Shifts.mul (a i) (bounded_shift F H (X i) (Z i))

lemma avg_finite (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1) :
    Shifts.bounded (shiftedScore F H s a X Z) :=
  ⟨1,fun v => avg.abs_le hs (fun i hi => effect_cap ha F X Z i hi v)⟩

lemma pick (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hg : r < avg s fun i => a i * (projected F H).F (X i) (Z i)) :
    ∃ v : Vec k, Bounded v 1 ∧ r < avg s fun i => a i * F.F (X i) (Z i+v) := by
  rw [← averaged F H X Z ha] at hg
  obtain ⟨x,hx⟩ := Shifts.select (avg_finite F H X Z hs ha) hg
  obtain ⟨p,hp⟩ := floor_reduce (x:Vec k)
  refine ⟨_,hp,hx.trans_eq (avg.congr ?_)⟩
  intro i _
  rw [← add_assoc,integral]
  rfl

variable {X Z F} (D : DJ.Expansion F (b^2))

def hidden (s : Finset β) (a : β → ℝ) (X : β → Vec d) (Z : β → Vec k) :=
  nullspace (active D s a X Z (cutoff b))

theorem high (hb : 100 ≤ b) (hs : s.Nonempty) (ha : ∀ i ∈ s, |a i| ≤ 1)
    (hr : exp (-(b^5)) ≤ r) (hu : r ≤ avg s fun i => a i * F.F (X i) (Z i)) :
    99*r/100 < avg s fun i => a i * (projected F (hidden D s a X Z)).F (X i) (Z i) := by
  let L := hidden D s a X Z
  have ht := constant hs (expansion D ha X Z L) (show 0 ≤ cutoff b from (exp_pos _).le)
    (fun _ => by simp [rowValue]) (fun _ _ => (wave.norm _).le)
    (fun j hj x => by rw [show rowValue j (x:Vec k) = 0 from x.property j hj,wave.zero])
  let v := avg s fun i => a i * F.F (X i) (Z i)
  have hh : v - (2*exp (-((b^2)^4)) + D.rows.card*(2*cutoff b)) ≤
      mean (shiftedScore F L s a X Z) := by
    apply lower (avg_finite F L X Z hs ha)
    intro x
    simpa only [v,shiftedScore,effect,AddSubgroup.coe_zero,add_zero] using ht x
  rw [← averaged F _ X Z ha]
  apply lt_of_lt_of_le _ hh
  change r ≤ v at hu
  linarith only [error D hb hr,hu]

end Signal
end FourTerm
