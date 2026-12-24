# stage.sh N InstallName CheckName : install and build one module, then check the next one
bash ../../tools/install.sh $2
timeout 580 bash ../../tools/build.sh $PWD/build$1.log "LogicUnity.CrossRepo.RoadCrossRoot$2" > b$1.txt 2>&1; tail -1 b$1.txt
grep -q "EXIT 0" b$1.txt && [ -n "$3" ] && { bash chk.sh $3 290 285 12000 | cut -c1-900 | head -120; ls -la $3.log; }
