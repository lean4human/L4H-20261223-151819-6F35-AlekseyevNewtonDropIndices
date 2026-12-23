import Modules.NewtonBlock000
import Modules.NewtonBlock001
import Modules.NewtonBlock002
import Modules.NewtonBlock003
import Modules.NewtonBlock004
import Modules.NewtonBlock005
import Modules.NewtonBlock006
import Modules.NewtonBlock007
import Modules.NewtonBlock008
import Modules.NewtonBlock009
import Modules.NewtonBlock010
import Modules.NewtonBlock011
import Modules.NewtonBlock012
import Modules.NewtonBlock013
import Modules.NewtonBlock014
import Modules.NewtonBlock015
import Modules.NewtonBlock016
import Modules.NewtonBlock017
import Modules.NewtonBlock018
import Modules.NewtonBlock019
import Modules.NewtonBlock020
import Modules.NewtonBlock021
import Modules.NewtonBlock022
import Modules.NewtonBlock023
import Modules.NewtonBlock024
import Modules.NewtonBlock025
import Modules.NewtonBlock026
import Modules.NewtonBlock027
import Modules.NewtonBlock028
import Modules.NewtonBlock029
import Modules.NewtonBlock030
import Modules.NewtonBlock031
import Modules.NewtonBlock032
import Modules.NewtonBlock033
import Modules.NewtonBlock034
import Modules.NewtonBlock035
import Modules.NewtonBlock036
import Modules.NewtonBlock037
import Modules.NewtonBlock038
import Modules.NewtonBlock039
import Modules.NewtonBlock040
import Modules.NewtonBlock041
import Modules.NewtonBlock042
import Modules.NewtonBlock043
import Modules.NewtonBlock044
import Modules.NewtonBlock045
import Modules.NewtonBlock046
import Modules.NewtonBlock047
import Modules.NewtonBlock048
import Modules.NewtonBlock049
import Modules.NewtonBlock050
import Modules.NewtonBlock051
import Modules.NewtonBlock052
import Modules.NewtonBlock053
import Modules.NewtonBlock054
import Modules.NewtonBlock055
import Modules.NewtonBlock056
import Modules.NewtonBlock057
import Modules.NewtonBlock058
import Modules.NewtonBlock059
import Modules.NewtonBlock060
import Modules.NewtonBlock061
import Modules.NewtonBlock062
import Modules.NewtonBlock063
import Modules.NewtonBlock064
import Modules.NewtonBlock065
import Modules.NewtonBlock066
import Modules.NewtonBlock067
import Modules.NewtonBlock068
import Modules.NewtonBlock069
import Modules.NewtonBlock070
import Modules.NewtonBlock071
import Modules.NewtonBlock072
import Modules.NewtonBlock073
import Modules.NewtonBlock074
import Modules.NewtonBlock075
import Modules.NewtonBlock076
import Modules.NewtonBlock077
import Modules.NewtonBlock078
import Modules.NewtonBlock079
import Modules.NewtonBlock080
import Modules.NewtonBlock081
import Modules.NewtonBlock082
import Modules.NewtonBlock083
import Modules.NewtonBlock084
import Modules.NewtonBlock085
import Modules.NewtonBlock086
import Modules.NewtonBlock087
import Modules.NewtonBlock088
import Modules.NewtonBlock089
import Modules.NewtonBlock090
import Modules.NewtonBlock091
import Modules.NewtonBlock092
import Modules.NewtonBlock093
import Modules.NewtonBlock094
import Modules.NewtonBlock095
import Modules.NewtonBlock096
import Modules.NewtonBlock097
import Modules.NewtonBlock098
import Modules.NewtonBlock099
import Modules.NewtonBlock100
import Modules.NewtonBlock101
import Modules.NewtonBlock102
import Modules.NewtonBlock103
import Modules.NewtonBlock104
import Modules.NewtonBlock105
import Modules.NewtonBlock106
import Modules.NewtonBlock107
import Modules.NewtonBlock108
import Modules.NewtonBlock109
import Modules.NewtonBlock110
import Modules.NewtonBlock111
import Modules.NewtonBlock112
import Modules.NewtonBlock113
import Modules.NewtonBlock114
import Modules.NewtonBlock115
import Modules.NewtonBlock116
import Modules.NewtonBlock117
import Modules.NewtonBlock118
import Modules.NewtonBlock119
import Modules.NewtonBlock120
import Modules.NewtonBlock121
import Modules.NewtonBlock122
import Modules.NewtonBlock123
import Modules.NewtonBlock124
import Modules.NewtonBlock125
import Modules.NewtonBlock126

namespace NewtonInterval

def allBlocks : List Segment := [
  block000,
  block001,
  block002,
  block003,
  block004,
  block005,
  block006,
  block007,
  block008,
  block009,
  block010,
  block011,
  block012,
  block013,
  block014,
  block015,
  block016,
  block017,
  block018,
  block019,
  block020,
  block021,
  block022,
  block023,
  block024,
  block025,
  block026,
  block027,
  block028,
  block029,
  block030,
  block031,
  block032,
  block033,
  block034,
  block035,
  block036,
  block037,
  block038,
  block039,
  block040,
  block041,
  block042,
  block043,
  block044,
  block045,
  block046,
  block047,
  block048,
  block049,
  block050,
  block051,
  block052,
  block053,
  block054,
  block055,
  block056,
  block057,
  block058,
  block059,
  block060,
  block061,
  block062,
  block063,
  block064,
  block065,
  block066,
  block067,
  block068,
  block069,
  block070,
  block071,
  block072,
  block073,
  block074,
  block075,
  block076,
  block077,
  block078,
  block079,
  block080,
  block081,
  block082,
  block083,
  block084,
  block085,
  block086,
  block087,
  block088,
  block089,
  block090,
  block091,
  block092,
  block093,
  block094,
  block095,
  block096,
  block097,
  block098,
  block099,
  block100,
  block101,
  block102,
  block103,
  block104,
  block105,
  block106,
  block107,
  block108,
  block109,
  block110,
  block111,
  block112,
  block113,
  block114,
  block115,
  block116,
  block117,
  block118,
  block119,
  block120,
  block121,
  block122,
  block123,
  block124,
  block125,
  block126
]


def goodSegments : List Segment → Prop
  | [] => True
  | s :: rest => validSegment s ∧ goodSegments rest

theorem valid_mem {segments : List Segment} (h : goodSegments segments)
    {s : Segment} (hm : s ∈ segments) : validSegment s := by
  induction segments with
  | nil => simp at hm
  | cons t rest ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih h.2 hm

theorem all_valid : goodSegments allBlocks :=
  ⟨valid000,
   valid001,
   valid002,
   valid003,
   valid004,
   valid005,
   valid006,
   valid007,
   valid008,
   valid009,
   valid010,
   valid011,
   valid012,
   valid013,
   valid014,
   valid015,
   valid016,
   valid017,
   valid018,
   valid019,
   valid020,
   valid021,
   valid022,
   valid023,
   valid024,
   valid025,
   valid026,
   valid027,
   valid028,
   valid029,
   valid030,
   valid031,
   valid032,
   valid033,
   valid034,
   valid035,
   valid036,
   valid037,
   valid038,
   valid039,
   valid040,
   valid041,
   valid042,
   valid043,
   valid044,
   valid045,
   valid046,
   valid047,
   valid048,
   valid049,
   valid050,
   valid051,
   valid052,
   valid053,
   valid054,
   valid055,
   valid056,
   valid057,
   valid058,
   valid059,
   valid060,
   valid061,
   valid062,
   valid063,
   valid064,
   valid065,
   valid066,
   valid067,
   valid068,
   valid069,
   valid070,
   valid071,
   valid072,
   valid073,
   valid074,
   valid075,
   valid076,
   valid077,
   valid078,
   valid079,
   valid080,
   valid081,
   valid082,
   valid083,
   valid084,
   valid085,
   valid086,
   valid087,
   valid088,
   valid089,
   valid090,
   valid091,
   valid092,
   valid093,
   valid094,
   valid095,
   valid096,
   valid097,
   valid098,
   valid099,
   valid100,
   valid101,
   valid102,
   valid103,
   valid104,
   valid105,
   valid106,
   valid107,
   valid108,
   valid109,
   valid110,
   valid111,
   valid112,
   valid113,
   valid114,
   valid115,
   valid116,
   valid117,
   valid118,
   valid119,
   valid120,
   valid121,
   valid122,
   valid123,
   valid124,
   valid125,
   valid126, True.intro⟩

theorem all_linked : linked 1 9730468973526866305515404629 allBlocks = true :=
  by decide +kernel

theorem exact_entries : dropPositions allBlocks = alekseyevEntries.map Prod.fst :=
  by decide +kernel

end NewtonInterval
