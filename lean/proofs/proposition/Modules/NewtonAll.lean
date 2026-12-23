import NewtonBlock000
import NewtonBlock001
import NewtonBlock002
import NewtonBlock003
import NewtonBlock004
import NewtonBlock005
import NewtonBlock006
import NewtonBlock007
import NewtonBlock008
import NewtonBlock009
import NewtonBlock010
import NewtonBlock011
import NewtonBlock012
import NewtonBlock013
import NewtonBlock014
import NewtonBlock015
import NewtonBlock016
import NewtonBlock017
import NewtonBlock018
import NewtonBlock019
import NewtonBlock020
import NewtonBlock021
import NewtonBlock022
import NewtonBlock023
import NewtonBlock024
import NewtonBlock025
import NewtonBlock026
import NewtonBlock027
import NewtonBlock028
import NewtonBlock029
import NewtonBlock030
import NewtonBlock031
import NewtonBlock032
import NewtonBlock033
import NewtonBlock034
import NewtonBlock035
import NewtonBlock036
import NewtonBlock037
import NewtonBlock038
import NewtonBlock039
import NewtonBlock040
import NewtonBlock041
import NewtonBlock042
import NewtonBlock043
import NewtonBlock044
import NewtonBlock045
import NewtonBlock046
import NewtonBlock047
import NewtonBlock048
import NewtonBlock049
import NewtonBlock050
import NewtonBlock051
import NewtonBlock052
import NewtonBlock053
import NewtonBlock054
import NewtonBlock055
import NewtonBlock056
import NewtonBlock057
import NewtonBlock058
import NewtonBlock059
import NewtonBlock060
import NewtonBlock061
import NewtonBlock062
import NewtonBlock063
import NewtonBlock064
import NewtonBlock065
import NewtonBlock066
import NewtonBlock067
import NewtonBlock068
import NewtonBlock069
import NewtonBlock070
import NewtonBlock071
import NewtonBlock072
import NewtonBlock073
import NewtonBlock074
import NewtonBlock075
import NewtonBlock076
import NewtonBlock077
import NewtonBlock078
import NewtonBlock079
import NewtonBlock080
import NewtonBlock081
import NewtonBlock082
import NewtonBlock083
import NewtonBlock084
import NewtonBlock085
import NewtonBlock086
import NewtonBlock087
import NewtonBlock088
import NewtonBlock089
import NewtonBlock090
import NewtonBlock091
import NewtonBlock092
import NewtonBlock093
import NewtonBlock094
import NewtonBlock095
import NewtonBlock096
import NewtonBlock097
import NewtonBlock098
import NewtonBlock099
import NewtonBlock100
import NewtonBlock101
import NewtonBlock102
import NewtonBlock103
import NewtonBlock104
import NewtonBlock105
import NewtonBlock106
import NewtonBlock107
import NewtonBlock108
import NewtonBlock109
import NewtonBlock110
import NewtonBlock111
import NewtonBlock112
import NewtonBlock113
import NewtonBlock114
import NewtonBlock115
import NewtonBlock116
import NewtonBlock117
import NewtonBlock118
import NewtonBlock119
import NewtonBlock120
import NewtonBlock121
import NewtonBlock122
import NewtonBlock123
import NewtonBlock124
import NewtonBlock125
import NewtonBlock126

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
