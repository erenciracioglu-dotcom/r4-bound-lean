module

public import FourTermBound.DVXLeftSum
public import FourTermBound.DVXOverlapMain

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {d : ℕ} {V : Matrix (Fin d) (Fin J.n) ℤ} {c : Pt J.n}

/-- A point of the padded progression, seen in the cyclic group. -/
lemma locate {x : Pt J.n} {v : Pt d} (h : pad J x = Progression.point J V c v) :
    project J x = project J c + step J V v := by
  have h1 := congrArg (lower J) h
  rw [lower_pad,Progression.point,Progression.linear,map_add,lower_pad,lower_pad] at h1
  exact h1

lemma project_sect (s : Padded J) : project J (sect J s) = lower J s := by
  rw [← lower_pad,pad_sect]

/-- If the representative of `y`, translated by `s`, lies over the point
`v` of the padded progression, then `y` is the point `v` of the cyclic
progression translated by minus the image of `s`. -/
lemma locate_read (y : Residue J) (s : Padded J) {v : Pt d}
    (h : pad J (read J y + sect J s) = Progression.point J V c v) :
    y = project J c + step J V v - lower J s := by
  have h1 := locate h
  rw [map_add,project_read,project_sect] at h1
  rw [← h1]
  abel

end DX
end FourTerm
